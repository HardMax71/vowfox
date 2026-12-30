import java.io.EOFException
import java.nio.charset.StandardCharsets.UTF_8

// Each worker has one caller. Keep the error stream separate from replies.
def withPolicy(executable: String, bundle: String, proof: Option[String])(use: (String => String) => Unit): Unit =
  val flags = proof.toList.flatMap(path => List("--proof", path))
  val command = List(executable, "run", "--ready") ++ flags ++ List(bundle)
  val worker = new ProcessBuilder(command*)
    .redirectError(ProcessBuilder.Redirect.INHERIT).start()
  try
    val input = worker.outputWriter(UTF_8)
    val output = worker.inputReader(UTF_8)

    def receive(): String =
      val reply = new StringBuilder
      var c = output.read()
      while c != '\n' do
        if c < 0 then throw new EOFException("Incomplete Vowfox reply")
        reply.append(c.toChar)
        c = output.read()
      reply.result()

    def decide(request: String): String =
      require(!request.exists(c => c == '\n' || c == '\r' || c == 0))
      input.write(request)
      input.newLine()
      input.flush()
      receive()

    val expected = if proof.isDefined then """{"ready":true,"sourceCertified":true}""" else """{"ready":true}"""
    require(receive() == expected, "Unexpected Vowfox greeting")
    use(decide)
  finally
    worker.destroyForcibly()
    worker.waitFor()

@main def client(executable: String, bundle: String, proof: String*): Unit =
  require(proof.size <= 1, "expected executable bundle [proof]")
  withPolicy(executable, bundle, proof.headOption) { decide =>
    val out = new java.io.OutputStreamWriter(System.out, UTF_8)
    for line <- scala.io.Source.fromInputStream(System.in, UTF_8.name()).getLines() do
      out.write(decide(line))
      out.write("\n")
      out.flush()
  }
