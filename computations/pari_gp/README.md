# Native `PARI/GP` Certifications (`12/12`)

Independent algebraic number field certifications executed with native `PARI/GP 2.19.1` (all base class groups certified with `bnfcertify = 1`, abelianity verified with `rnfisabelian = 1`).

## Scripts and transcripts

| Script | Computations covered | Recorded transcript |
|---|---|---|
| `certify_p8_pari.gp` | 5 relative quartic/degree-4 presentations: $T_B, F_0$ (`-283`), $F_4, F_R$ (`-1371`), $F_{11}$ (`-3267`) | [`transcripts/pari_p8_cert_transcript.txt`](transcripts/pari_p8_cert_transcript.txt) |
| `certify_p19.gp` | 1 relative quartic presentation: $P_{19}$ (`-3267`, norm-19 prime) | [`transcripts/pari_p19_cert_transcript.txt`](transcripts/pari_p19_cert_transcript.txt) |
| `certify_p8d_deg18_and_4O.gp` | 3 degree-18 presentations ($\Phi_9$ at `-108`; $f_{\mathrm{pub}}, g_{\mathrm{pub}}$ at `-588` with `#nfisisom = 18`) and 3 full dyadic narrow ray groups ($2\mathcal{O}, 4\mathcal{O}$ at `-283`, `-1371`, `-3267`) | [`transcripts/pari_p8d_deg18_4O_transcript.txt`](transcripts/pari_p8d_deg18_4O_transcript.txt) |

## Reproducing locally

```bash
gp -q < certify_p8_pari.gp
gp -q < certify_p19.gp
gp -q < certify_p8d_deg18_and_4O.gp
```
