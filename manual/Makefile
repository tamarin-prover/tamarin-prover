PANDOC = pandoc
IFORMAT = markdown
FLAGS = --standalone --toc --toc-depth=2

TEMPLATE_HTML = templates/template.html
TEMPLATE_TEX = templates/template.latex

SRC = $(sort $(wildcard src/*.md))
# Chapters in the HTML navigation; 000_prelims.md holds notes for manual authors.
CHAPTERS = $(filter-out src/000_prelims.md,$(SRC))
OBJ = $(subst .md,.html,$(subst src,book,$(SRC)))
TMP = $(subst src,tmp,$(SRC))

# The HTML navigation labels builds of master with the Tamarin release and all
# other builds as the development branch.
MANUAL_BRANCH ?= $(shell git rev-parse --abbrev-ref HEAD 2>/dev/null)
CABAL = $(wildcard ../tamarin-prover.cabal)
TAMARIN_VERSION ?= $(if $(CABAL),$(shell sed -n 's/^version: *//p' $(CABAL)))
PUBLISHED_BRANCH := $(if $(filter master,$(MANUAL_BRANCH)),master,develop)
EDITION := $(PUBLISHED_BRANCH)$(if $(filter master,$(PUBLISHED_BRANCH)),-$(TAMARIN_VERSION))
HTML_BUILD := tmp/html/$(EDITION)
PDF_PATH := tex/tamarin-manual.pdf
PDF_URL := https://tamarin-prover.com/manual/$(PUBLISHED_BRANCH)/$(PDF_PATH)
ifneq ($(filter pdf,$(MAKECMDGOALS)),)
HTML_BUILD := $(HTML_BUILD)/with-pdf
PDF_URL := ../$(PDF_PATH)
endif
HTML_PAGES := $(patsubst book/%,$(HTML_BUILD)/%,$(OBJ))

all: $(OBJ)

tmp/%.md: src/%.md ./filter.py grammar/grammar.ebnf
	./filter.py $< $@

$(HTML_BUILD)/navigation.stamp: src $(SRC) ./chapters.py
	@mkdir -p $(@D)
	./chapters.py $(@D) "$(PUBLISHED_BRANCH)" "$(TAMARIN_VERSION)" \
	  --pages $(SRC) --chapters $(CHAPTERS)
	touch $@

# --mathml is deprecated from pandoc 3.11 in favour of --math-method=mathml,
# which older versions such as the one used for deployment do not support.
$(HTML_PAGES): $(HTML_BUILD)/%.html: tmp/%.md $(HTML_BUILD)/navigation.stamp $(TEMPLATE_HTML) latex_macros
	$(PANDOC) --mathml \
	  --variable=pdf-url="$(PDF_URL)" \
	  --metadata-file=$(HTML_BUILD)/$*.json \
	  --template $(TEMPLATE_HTML) -s -f $(IFORMAT) \
	  --citeproc \
	  --bibliography=src/manual.bib \
	  -t html $(FLAGS) -o $@ $<

# Publish the requested edition even when switching back to a cached build.
.PHONY: FORCE
FORCE:

book/%.html: $(HTML_BUILD)/%.html FORCE
	@cmp -s $< $@ || cp $< $@

pdf:	$(TMP) $(TEMPLATE_LATEX) latex_macros
	sed 's,[0-9]*_.*.html#,#,' < $(TMP) > tex/all.md
	echo "\n# References\n\n" >> tex/all.md
	$(PANDOC) -f $(IFORMAT) \
	  --template $(TEMPLATE_TEX) --pdf-engine=xelatex $(FLAGS) \
	  --citeproc \
	  --bibliography=src/manual.bib \
	  -o tex/tamarin-manual.tex tex/all.md
	make -C tex

simple: $(TMP) $(TEMPLATE_LATEX) latex_macros
	$(PANDOC) -f $(IFORMAT) \
	  --template $(TEMPLATE_TEX) --pdf-engine=xelatex $(FLAGS) \
	  --bibliography=src/manual.bib \
	  -o tex/tamarin-manual.tex $(TMP)
	make -C tex


grammar/grammar.ebnf: ../tree-sitter/tree-sitter-spthy/grammar.js 
	cd grammar && npm install
	cd grammar && node generate-ebnf.js ../../tree-sitter/tree-sitter-spthy/grammar.js > grammar.ebnf

clean:
	-rm -rf tmp/html
	-rm -f book/*.html tex/*.pdf tmp/*.md tmp/*.json tmp/navigation.stamp grammar/grammar.ebnf
