"""A loader-free PIE for freestanding Linux x86-64 programs only."""

import struct

# Keep symbols and section headers. Code and constants share one RX mapping.
SCRIPT = b"""ENTRY(_start)
PHDRS {
    code PT_LOAD FILEHDR PHDRS FLAGS(5);
    stack PT_GNU_STACK FLAGS(6);
}
SECTIONS {
    . = SIZEOF_HEADERS;
    .text : { *(.text .text.*) } :code
    .rodata : { *(.rodata .rodata.*) } :code
    .unsupported : {
        *(.data .data.* .bss .bss.* COMMON .tdata* .tbss* .got .got.* .plt .plt.*)
        *(.init .fini .init_array* .fini_array* .ctors* .dtors* .rela.* .rel.*)
    } :code
    ASSERT(SIZEOF(.unsupported) == 0, "runtime requires initialization")
    /DISCARD/ : { *(.dynamic .dynstr .dynsym .gnu.hash .hash .gnu.version* .comment) }
}
"""


def compact(binary):
    """Check ELF layout independently before accepting the custom link."""
    if len(binary) < 176 or binary[:7] != b"\x7fELF\x02\x01\x01":
        return False
    kind, machine, _, entry, ph, sh, _, _, ps, pn, ss, sn = struct.unpack_from(
        "<HHIQQQIHHHHH", binary, 16
    )
    if (kind, machine, ph, ps, pn, ss) != (3, 62, 64, 56, 2, 64):
        return False
    if not sn or sh + sn * ss > len(binary):
        return False
    load, flags, off, addr, _, size, mem, align = struct.unpack_from("<II6Q", binary, ph)
    if (load, flags, off, addr) != (1, 5, 0, 0) or not (176 <= entry < size <= len(binary)):
        return False
    if mem != size or align < 4096:
        return False
    if struct.unpack_from("<II", binary, ph + ps) != (0x6474E551, 6):
        return False
    for i in range(sn):
        typ, bits, va, start, length = struct.unpack_from("<I4Q", binary, sh + i * ss + 4)
        if length and (typ in (4, 6, 9, 19) or bits & 1):
            return False
        if bits & 2 and (start != va or start + length > size):
            return False
    return True
