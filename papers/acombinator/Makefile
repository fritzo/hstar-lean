LATEXMK ?= latexmk
export BIBINPUTS := $(abspath ..):$(BIBINPUTS)

.PHONY: all clean watch

all:
	$(LATEXMK) -pdf -interaction=nonstopmode -halt-on-error -outdir=build main.tex

clean:
	$(LATEXMK) -C -outdir=build main.tex

# Install the watcher on macOS with: brew install watchexec
watch:
	watchexec --postpone --watch main.tex --on-busy-update queue -- $(MAKE) all
