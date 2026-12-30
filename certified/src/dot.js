'use strict';
// Each chunk fits signed i32 including its horizontal reduction:
// sum(255*i, i=1..4096) = 2139617280 and 32768*255² = 2130739200.
// Independent accumulators let the processor issue several multiply-adds
// at once. Position weights restart at one, so add origin * sum(bytes).
module.exports=function dot(emit,data,n,cursor,position){
  const limit=position?4096:32768;
  emit(`#if defined(__AVX2__) && !defined(RAPTOR_NO_AVX2) && (defined(__GNUC__) || defined(__clang__))
    typedef uint8_t Raw __attribute__((vector_size(16)));
    typedef short Words __attribute__((vector_size(32)));
    typedef int Sums __attribute__((vector_size(32)));
    const Words index = {1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16};
    ${position?'':`
#if defined(__AVX512BW__) && defined(__clang__) && __clang_major__ >= 15 && !defined(RAPTOR_NO_AVX512)
    // One masked load covers every length from 1 to 64 inclusive.
    // Separate even and odd unsigned bytes before signed pair products.
    if (${n} > 0 && ${n} <= 64) {
        typedef char Raw64 __attribute__((vector_size(64)));
        typedef uint16_t Wide __attribute__((vector_size(64)));
        typedef short Signed __attribute__((vector_size(64)));
        const uint64_t mask = ~uint64_t(0) >> (64 - ${n});
        const Wide v = (Wide)__builtin_ia32_loaddquqi512_mask((const Raw64*)${data},Raw64{},mask);
        const Signed even = (Signed)(v & 255), odd = (Signed)(v >> 8);
        const auto squares = __builtin_ia32_pmaddwd512(even,even) + __builtin_ia32_pmaddwd512(odd,odd);
        foldResult += __builtin_reduce_add(squares);
        ${cursor}=${n};
    } else
#else
    // Cover 32..64 bytes with two independent end loads.
    // The last 32 contribute only at one-based positions above 32.
    if (${n} >= 32 && ${n} <= 64) {
        auto square16 = [&](int j, Words keep) {
            Raw bytes;
            __builtin_memcpy(&bytes,${data}+j,16);
            const Words x=__builtin_convertvector(bytes, Words)&keep;
            return __builtin_ia32_pmaddwd256(x,x);
        };
        const int j=int(${n}-32);
        const Sums head=square16(0,~Words{})+square16(16,~Words{});
        const Sums end=square16(j,index>short(32-j))+square16(j+16,index>short(16-j));
        const Sums both=head+end;
        for(int k=0;k<8;++k) foldResult+=both[k];
        ${cursor}=${n};
    } else
#endif
`}
    if (${n} >= 16 && ${n} <= 128) {
        Sums partial = {};
        ${position?'Words weights = index;':''}
        int j = 0;
        do {
            Raw bytes;
            __builtin_memcpy(&bytes, ${data}+j, 16);
            const Words x = __builtin_convertvector(bytes, Words);
            partial += __builtin_ia32_pmaddwd256(x, ${position?'weights':'x'});
            ${position?'weights += short(16);':''}
            j += 16;
        } while (j + 16 <= ${n});
        if (j < ${n}) {
            Raw bytes;
            __builtin_memcpy(&bytes, ${data}+(${n}-16), 16);
            const Words at = index + short(${n}-16);
            const Words x = __builtin_convertvector(bytes, Words) & (at > short(j));
            partial += __builtin_ia32_pmaddwd256(x, ${position?'at':'x'});
        }
        for (int k=0;k<8;k++) foldResult += partial[k];
        ${cursor} = ${n};
    } else while (${n} - ${cursor} >= 128) {
        const int64_t left = ${n} - ${cursor};
        const int len = left < ${limit} ? int(left & ~127) : ${limit};
        const uint8_t *src = ${data} + ${cursor};
        alignas(64) Sums partial[8] = {};
        ${position?`typedef char Bytes __attribute__((vector_size(32)));
        auto total = __builtin_ia32_psadbw256(Bytes{}, Bytes{});`:''}
        for (int j=0;j<len;j+=128) {
            for (int k=0;k<8;k++) {
                Raw bytes;
                __builtin_memcpy(&bytes, src+j+16*k, 16);
                const Words x = __builtin_convertvector(bytes, Words);
                partial[k] += __builtin_ia32_pmaddwd256(x, ${position?'index + short(j+16*k)':'x'});
            }
            ${position?`for (int k=0;k<4;k++) {
                Bytes bytes;
                __builtin_memcpy(&bytes, src+j+32*k, 32);
                total += __builtin_ia32_psadbw256(bytes, Bytes{});
            }`:''}
        }
        Sums block = {};
        for (int k=0;k<8;k++) block += partial[k];
        int value = 0;
        for (int k=0;k<8;k++) value += block[k];
        ${position?`int64_t sum = 0;
        for (int k=0;k<4;k++) sum += total[k];
        foldResult += ${cursor} * sum + value;`:'foldResult += value;'}
        ${cursor} += len;
    }
#endif`);
};
