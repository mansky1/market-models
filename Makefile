all: Makefile.rocq
	$(MAKE) -f Makefile.rocq

Makefile.rocq: _CoqProject
	rocq makefile -f _CoqProject -o Makefile.rocq

# Not Makefile.rocq's own clean: that also removes X.tex for every X.v,
# and spot_market.tex is a source file.
clean:
	rm -f *.vo *.vos *.vok *.glob .*.aux .*.d
	rm -f Makefile.rocq Makefile.rocq.conf

.PHONY: all clean
