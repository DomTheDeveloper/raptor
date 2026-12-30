/* Architectural data only. No serial numbers, hostnames or program inputs. */
#include <cpuid.h>
#include <stdio.h>
#include <string.h>
int main(void) {
    unsigned a,b,c,d;
    if (!__get_cpuid(0,&a,&b,&c,&d)) return 1;
    char vendor[13]={0};
    memcpy(vendor,&b,4); memcpy(vendor+4,&d,4); memcpy(vendor+8,&c,4);
    int amd = !strcmp(vendor,"AuthenticAMD");
    if (!__get_cpuid(1,&a,&b,&c,&d)) return 1;
    unsigned fam=(a>>8)&15, model=(a>>4)&15;
    if (fam==6 || fam==15) model|=(a>>12)&240;
    if (fam==15) fam+=(a>>20)&255;
    printf("%s %u %u %u %u\n",vendor,fam,model,a&15,c>>31);
    unsigned bmi2 = __get_cpuid_count(7,0,&a,&b,&c,&d) && (b&bit_BMI2);
    printf("%u\n",bmi2);
    unsigned leaf=amd ? 0x8000001du : 4u;
    for(unsigned i=0;i<32 && __get_cpuid_count(leaf,i,&a,&b,&c,&d) && (a&31);++i){
        unsigned line=(b&4095)+1, ways=(b>>22)+1;
        unsigned long long size=(c+1ULL)*line*ways*(((b>>12)&1023)+1);
        printf("%u %u %u %llu\n",(a>>5)&7,a&31,line,size);
    }
}
