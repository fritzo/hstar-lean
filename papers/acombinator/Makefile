LATEXMK ?= latexmk
export BIBINPUTS := $(abspath ..):$(BIBINPUTS)

.PHONY: all arxiv clean watch

all:
	$(LATEXMK) -pdf -interaction=nonstopmode -halt-on-error -outdir=build main.tex

arxiv: all
	rm -rf build/arxiv
	mkdir -p build/arxiv
	{ printf '\\pdfoutput=1\n'; sed -e '/^[[:space:]]*%/d' -e 's/^\\date{\\today}/\\date{}/' main.tex | cat -s; } > build/arxiv/main.tex
	cp build/main.bbl build/arxiv/
	COPYFILE_DISABLE=1 tar -czf build/arxiv.tar.gz -C build/arxiv main.tex main.bbl

clean:
	$(LATEXMK) -C -outdir=build main.tex
	rm -rf build/arxiv build/arxiv.tar.gz

# Install the watcher on macOS with: brew install watchexec
watch:
	watchexec --postpone --watch main.tex --on-busy-update queue -- $(MAKE) all
