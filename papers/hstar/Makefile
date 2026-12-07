LATEXMK ?= latexmk
export BIBINPUTS := $(abspath ..):$(BIBINPUTS)

.PHONY: all clean

all:
	$(LATEXMK) -pdf -interaction=nonstopmode -halt-on-error -outdir=build main.tex

clean:
	$(LATEXMK) -C -outdir=build main.tex
