
/* Every live row stores ordered unique adjacent vertices followed by
   copies of its own id. Reciprocity and odd grid width imply bipartiteness. */
#include <limits.h>
unsigned raptor_grid_checked(const Graph *g, unsigned s, unsigned t,
                             uint8_t *out, uint8_t *scratch, unsigned width){
    if(!g || !out || !scratch || s>=g->size || t>=g->size) return UINT_MAX;
    if(!((width==9 && g->size==63) || (width==11 && g->size==99) ||
         (width==13 && g->size==117))) return UINT_MAX;
    for(unsigned u=0;u<g->size;u++){
        const Row *row=&g->row[u];
        if(row->degree>4) return UINT_MAX;
        for(unsigned j=0;j<4;j++){
            unsigned v=row->edge[j];
            if(j>=row->degree){
                if(v!=u) return UINT_MAX;
                continue;
            }
            if(v>=g->size || memchr(row->edge,v,j)) return UINT_MAX;
            unsigned d=u>v?u-v:v-u;
            if(d!=width && !(d==1 && u/width==v/width)) return UINT_MAX;
            if(g->row[v].degree>4 ||
               !memchr(g->row[v].edge,u,g->row[v].degree)) return UINT_MAX;
        }
    }
    return raptor_grid(g,s,t,out,scratch,width);
}
