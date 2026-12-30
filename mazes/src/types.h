#pragma once
#include <stdint.h>
#include <stddef.h>
#include <string.h>
#include <stdio.h>
enum { CAP=128, DEG=4 };
typedef struct { uint8_t edge[DEG]; unsigned degree; } Row;
typedef struct { Row row[CAP]; unsigned size; } Graph;
typedef struct { uint8_t pos[128],end[128],id[128]; } Index;
_Static_assert(sizeof(Index)==384,"unexpected row size");
typedef unsigned (*Query)(const void *restrict,unsigned,uint8_t *restrict);
unsigned raptor_indexed(const void *restrict,unsigned,uint8_t *restrict);
unsigned raptor_stream(const void *restrict,unsigned,uint8_t *restrict);
unsigned raptor_scalar(const void *restrict,unsigned,uint8_t *restrict);
unsigned raptor_solve(const Graph *restrict,unsigned,unsigned,uint8_t *restrict);
unsigned raptor_directed(const Graph *restrict,unsigned,unsigned,uint8_t *restrict);
void raptor_prepare(const Graph *restrict,unsigned,Index *restrict);
void raptor_prepare_all(const Graph *restrict,Index *restrict);
