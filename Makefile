CFLAGS = -O2 -fno-strict-aliasing
rjakfis: rjakfis.dats shim.cats
	patscc $(CFLAGS) -D_DEFAULT_SOURCE -DATS_MEMALLOC_GCBDW -I. -o $@ rjakfis.dats -lgc
clean:
	rm -f rjakfis rjakfis_dats.c
.PHONY: clean
