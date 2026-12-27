# Build with Rocq 9.x:  make
# The files use the compiled files of ../state.
all: state CoqMakefile
	$(MAKE) -f CoqMakefile

state:
	$(MAKE) -C ../state

CoqMakefile: _CoqProject
	rocq makefile -f _CoqProject -o CoqMakefile

clean:
	if [ -f CoqMakefile ]; then $(MAKE) -f CoqMakefile clean; fi
	rm -f CoqMakefile CoqMakefile.conf .CoqMakefile.d

.PHONY: all state clean
