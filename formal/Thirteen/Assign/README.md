# A complete graph for the weighted Boolean sum

[Main.lean](Main.lean) gives the equality of the Gaussian
network and an expression on a complete directed graph with
loops and two parallel channels per ordered pair. The graph
sum is defined in [Clique.Data](../Clique/Data.lean).
For $K$ vertices let $n$ be the incidence budget of
the Gaussian network at scale $h$. The hypotheses are
$4\le h,\ 1\le K,\ K^8\le 2^h$.

1. [Code.lean](Code.lean) colors the original variables and
   checks separately by the existing two rounds of
   [load balancing](../Contraction/Schedule.lean). Each vertex
   owns at most $2n/K$ variables. Each directed pair receives
   at most $3n/K^2$ argument occurrences. This includes
   occurrences at the same vertex.
2. [Route.lean](Route.lean) sends an injective encoding of
   the bit vector of occurrences on the first channel. The
   second channel carries a fixed label. Both channels have
   weight $(\lfloor32n/K^2\rfloor+2)^2$.
   [Boson.Embed](../Boson/Embed.lean) supplies enough
   integer partitions of that weight.
3. [Local.lean](Local.lean) lets a vertex use its state of
   incoming and outgoing labels only if it has an extension to
   a global bit assignment agreeing with the vertex's own bits.
   It evaluates all checks it owns on any such extension.
   Incoming labels determine all arguments of those checks.
   At fixed global bits, outgoing labels are forced, so exactly
   one tuple of mutually consistent vertex states contributes
   the original product of checks. This also handles variables
   with no occurrences.
4. [Network.lean](Network.lean) sums only local assignments
   at each vertex. An entry is a sum of at most
   $2^{\lfloor32n/K\rfloor+1}$ exponentials. Its slopes belong
   to the admissible grid because they come from ordinary bit
   assignments extended by zeros off the vertex. The sum of
   the channel weights is at most $4096n^2/K^2$.

The two formal conclusions are $\texttt{Assign.graph}$
and $\texttt{Assign.graph_energy}$. The constants allow slack
for integer division. No restriction on the scalar coefficients
or on the sizes of the check tables is used.
