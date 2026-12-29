# Vectored file replay · 向量文件读写复验

[Guide](../README.md) · [中文导读](zh.md) · [Lean](../MlKem/Vectored.lean) ·
[CLI](../scripts/vectored.py) · [LeanFactory](https://github.com/shencebebetterme/LeanFactory)

## What the file contained · 文件内容

The [capture](../scripts/capture_vectored.py) takes only the public bytes from
[encoding2](../examples/encoding2.json) and [encoding3](../examples/encoding3.json).
It checks both input file digests first. Each local file holds one application
frame, a two-byte unsigned big-endian length followed by that many opaque bytes.
The payload sizes 800 and 1,184 produce headers `03 20` and `04 a0`.

[采集脚本](../scripts/capture_vectored.py)先核对两份输入文件的摘要，只取其中的
`public` 字节串。每个本地文件写入一帧应用数据，前两字节按无符号大端格式
记录载荷长度，之后是原始载荷。800 和 1,184 字节分别对应帧头 `03 20` 和 `04 a0`。

| Trace · 记录 | `pwritev` | `preadv` | Unused bytes · 未写入的读缓冲区字节 | Changed file bytes · 文件差异 |
|---|---|---|---:|---:|
| [Body · 帧内短写](../examples/vectored/body.json) | 743, 59 | 1, 410, 391, 0 | 24 | 0 |
| [Header · 帧头短写](../examples/vectored/header.json) | 1, 1185 | 1, 410, 410, 365, 0 | 50 | 0 |
| [Retry · 错位重试](../examples/vectored/retry.json) | 743, 59 | 1, 410, 391, 0 | 24 | 27 |

For the 800-byte payload, the first call consumed 229 bytes of the last
256-byte vector. The correct retry supplied the slice `[229, 256)` and
the final 32-byte vector. The fault run deliberately passed `[228, 255)`
instead. Both retries wrote 59 bytes to file offset 743. The recorded byte
there changed from 174 to 129. The last 32 bytes stayed intact. A separate
`pread` and the scatter reads observed the same file in each run.

载荷为 800 字节时，首轮写入停在最后一个 256 字节向量的第 229 字节之后。
正确重试提交该向量的 `[229, 256)` 切片和末尾的 32 字节向量，故障运行有意改用
`[228, 255)`。两次重试都从文件偏移 743 写入 59 字节，该位置从 174 变成 129。
末尾 32 字节保持不变。每次独立的 `pread` 和分散读取都观察到相同文件内容。

## Reproduce · 复验与复采

Replay uses the repository's Lean 4.35.0 and Python 3.10+ standard library.
The optional capture was run with CPython 3.13.2 on Linux x86-64. Run these
commands in the repository root. No network, third-party Python packages or
source rebuild of the public examples are required.

离线复验需要仓库锁定的 Lean 4.35.0 和 Python 3.10+ 标准库。以下脚本在仓库根目录执行。
复采环境是 Linux x86-64 和 CPython 3.13.2。无需联网、额外 Python 包或重新生成原始公开记录。

```sh
set -eu
lake build
out=$(mktemp -d)
python3 -S scripts/capture_vectored.py "$out/fresh"
for name in body header retry; do
  cmp "examples/vectored/$name.json" "$out/fresh/$name.json"
  issue=0
  verify=0
  python3 -S scripts/vectored.py "$out/fresh/$name.json" --write "$out/$name.lean" || issue=$?
  python3 -S scripts/vectored.py "examples/vectored/$name.json" --verify "$out/$name.lean" || verify=$?
  case "$name" in
    body|header) test "$issue/$verify" = 0/0 ;;
    retry) test "$issue/$verify" = 1/1 ;;
  esac
done
```

The capture needs a new or empty output directory. It temporarily lowers the
soft `RLIMIT_FSIZE` of the single-threaded capture process for one write
to an empty temporary regular file and restores it before retrying. It never
raises the inherited limit. The returned counts and the file bytes are measured
after real Linux calls. The deliberately misplaced memory view belongs to
the test application. To replay without capturing, use the
[archived JSON files](../examples/vectored/) directly.

采集目标须为新目录或空目录。单线程采集进程仅在对空临时文件首次写入时下调自身
`RLIMIT_FSIZE` 软限制，重试前立即恢复，不会提高继承的上限。返回计数和文件字节
来自实际 Linux 调用。错位的缓冲区视图由测试应用传入。只做离线核对时可直接使用
[已归档的 JSON](../examples/vectored/)。

The [Linux test](../tests/vectored.py) also exercises all 1,986 possible short
first writes across the two frames. For the 1,978 cuts inside a vector it
performs an additional run with the displaced view. It compares the actual
file with an independent byte slice calculation, the Python diagnosis and
[a separate Lean reader](../tests/VectoredSweep.lean) running the executable
checker. The three archived traces have individual kernel certificates.

[Linux 测试](../tests/vectored.py)还遍历两份数据帧共 1,986 个可能的首轮短写位置。
其中 1,978 个位置落在向量内部，分别再用错位视图执行一次。测试用独立的字节
切片计算核对实测文件及 Python 诊断，并通过[独立的 Lean 读取器](../tests/VectoredSweep.lean)
在每份实测记录上运行可执行检查器。三份归档记录另有内核复验证书。

```sh
python3 -S tests/vectored.py Vectored.test_every_short_write
```

## Input and verdicts · 输入与判定

Each UTF-8 JSON object is self-contained, with at most 65,536 input bytes.
Only the listed fields are accepted. The decoder rejects duplicate keys,
floating-point numbers, booleans in integer fields and invalid hex.
Every byte string uses two hex digits per byte without separators.

每份 UTF-8 JSON 为独立输入，最多 65,536 字节。只接受下表字段，拒绝重名键、
浮点数、用作整数的布尔值及非法十六进制。每个字节用两位十六进制表示，不加分隔符。

| Field · 字段 | Meaning and CLI bounds · 含义及命令行限值 |
|---|---|
| `schema` | `"vectored-v1"` |
| `payload` | Source bytes, at most 2,048 · 原始字节，最多 2,048 |
| `file` | Independent file read, at most 4,096 · 独立读回的文件，最多 4,096 字节 |
| `writes`, `reads` | At most 16 calls and 6,144 vector bytes per direction · 每方向最多 16 次调用、共 6,144 字节向量数据 |
| `offset`, `count` | Zero-based file position and returned count in each call, integers 0–65,535 · 每次调用的文件偏移和返回计数，整数范围 0–65,535 |
| `buffers` | 1–16 byte strings per call, up to 4,096 bytes each, including empty vectors · 每次调用含 1–16 个字节串，单个最多 4,096 字节，允许空向量 |

Writes record the supplied vectors. They may be short, must make progress,
and must offer a prefix of the remaining frame. Reads record the entire
destination after each call. Their total capacity must be positive. The
checker expects the smaller of capacity and remaining file length to be
returned, including zero at EOF. Bytes past that count must still equal
the initial marker `a5`. An EOF probe is optional. The captures include
a five-byte probe in the unused-byte count.

写入记录调用前的向量。每次至少写一个字节，允许短写，提交的内容必须是剩余帧的前缀。
读取记录调用后的完整缓冲区。总容量须大于零，返回计数取容量和剩余文件长度的较小值，
到文件末尾返回零。返回范围外的字节必须仍等于初始标记 `a5`。文件末尾的额外探测可选，
这里的未用字节数包括该探测的五字节缓冲区。

| Exit · 退出码 | Meaning · 含义 |
|---|---|
| 0 | Accepted observation, with or without proof output · 观测通过 |
| 1 | Rejected observation, including successful verification of a refusal proof · 观测被拒绝，拒绝证书验证成功也返回 1 |
| 2 | Malformed input, stale proof (`certificate mismatch`), file or tool error · 格式、证书错配、文件或工具错误 |

The bare CLI, `--write` and `--verify` print the same JSON measurements for
a given observation. `--write` requires a new output file. Each proof carries
the exact input SHA-256 and typed bytes. The verifier compares the regenerated
source before running only its own version with `lean --trust=0`. Relocating
the JSON preserves validity. Adding even one newline requires reissuing it.

同一记录的裸命令、`--write` 和 `--verify` 输出相同的 JSON 指标。
`--write` 只创建新文件。证书含完整输入的 SHA-256 和有类型的字节数据。
验证器先比对自行生成的源码，再用 `lean --trust=0` 运行重建版本。
移动文件后证书仍可复验，追加一个换行就须重新签发。

## Proof boundary · 证明边界

[`MlKem.Vectored.sound`](../MlKem/Vectored.lean) derives `Lossless` from
per-call checks. `Delivery.positions` covers each offset once in order.
`Delivery.cut` gives the exact prefix even inside a partially consumed vector.
`Delivery.cell` identifies the source of any vector slot or its unused marker.
The readback decodes to the entire payload while preserving any subsequent bytes.
`complete` proves the converse, so a refusal also proves `¬Lossless` for that
record. On the faulty recording, `sameCopies` and `changedRead` prove that
the write prefix, file and readback agree and expose the incorrect read byte.

[`MlKem.Vectored.sound`](../MlKem/Vectored.lean)从逐次调用检查推出 `Lossless`。
`Delivery.positions` 证明所有偏移按序覆盖一次，`Delivery.cut` 证明在部分传输的向量内
取任意断点也能得到对应前缀，`Delivery.cell` 确定任意槽位的来源或未用标记。
解码返回完整载荷并保留任意后续字节。`complete` 证明逆向蕴含，因此拒绝证书也能证明
该记录不满足 `Lossless`。在实测反例中，`sameCopies` 和 `changedRead` 证明已写入的字节、
文件和读回结果一致，并指出读回字节的差异。

The model covers sequential, successful positional I/O on one regular file.
Its evidence depends on the supplied bytes, observations, JSON/hex decoding,
source rendering and digest calculation. An unchanged marker certifies the
final byte value, even if a write restored that value. Concurrent changes, OS behavior,
I/O errors, the provenance of the observations and the meaning of the
opaque payload are outside the proof. See [Lean controls](../tests/Vectored.lean)
and [CLI tests](../tests/vectored.py).

模型限于单个普通文件上顺序执行、调用成功的定位读写。证据依赖给定字节、观测记录、
JSON 与十六进制解析、证明源码生成及摘要计算。标记相同只能说明最终值一致，无法判断
是否写入后又恢复原值。并发修改、操作系统实现、I/O 错误、
观测来源和载荷含义均在证明范围外。参见 [Lean 对照测试](../tests/Vectored.lean)
和[命令行测试](../tests/vectored.py)。
