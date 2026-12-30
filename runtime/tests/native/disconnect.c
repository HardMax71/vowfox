// Use a normal C signal disposition. The fake worker closes its input
// before acknowledging startup, so the first write must fail.
#include "vowfox.h"
#include <signal.h>
#include <stdio.h>
#include <unistd.h>

int main(int argc, char **argv) {
    if (argc == 4) {
        if (close(STDIN_FILENO)) return 1;
        puts("{\"ready\":true}");
        return 0;
    }
    if (signal(SIGPIPE, SIG_DFL) == SIG_ERR) return 2;
    Vowfox *worker = vowfox_open(argv[0], "unused.turn");
    if (!worker) return 3;
    int failed = vowfox_decide(worker, "{}") != NULL ||
                 vowfox_decide(worker, "{}") != NULL;
    vowfox_close(worker);
    if (signal(SIGPIPE, SIG_DFL) != SIG_DFL) return 4;
    return failed;
}
