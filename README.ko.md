[English](README.md) | **한국어**

# 복소 3차체 타원 감마 상호법칙 — 연구 원자료 및 형식 검증 파이프라인

이 저장소는 **복소 3차체**(유리수체에 3차 방정식의 근을 붙여 만든 수체 가운데 실수 근이 1개, 복소수 근이 2개인 수체)에서의 베르주롱–샤롤루아–가르시아(BCG) 타원 감마 추측을 대상으로 작성한 수학 원고, Lean 4(컴퓨터가 수학 증명의 논리를 한 줄씩 직접 검사하는 프로그램) 형식 증명, 독립 `PARI/GP` 및 정확 파이썬 검증, 그리고 이를 만들고 감사하는 데 사용한 검증 파이프라인을 모아 둔 곳입니다.

이 저장소에는 서로 다른 검증 단계의 자료가 함께 들어 있습니다. 증명의 대수적·구조적 핵심(§2.3–§7.1)과 구조적 장애물은 Lean 4로 형식화되어 통과했으며(`48/48` 명제, 임의 공리 `0`개), 아직 수학 라이브러리(`Mathlib`)에 없는 무한곱·복소 경로 적분 계산과 고전 대수적 정수론 정리는 증명 없는 가정(`axiom`) 대신 명시적인 입력 구조체(`structure`)로 분리하고, 각 입력 구조체를 실제로 만족하는 구체적 숫자·수체 예시를 Lean 4 안에서 직접 증명해 두었습니다. 아직 형식화되지 않은 부분(복소해석 수렴 오차 계산, §7.2 절대 쿠머 상호법칙의 최종 조립 등)은 독립적인 인간 수학자의 동료 심사를 거치지 않았으며 오류가 있을 수 있습니다.

**이 원고는 완성된 학술 논문이 아니라 연구 원자료(raw research data)로 보아 주시기를 바랍니다.** 공로, 우선권, 동시기 연구와의 관계 판단은 수학계에 온전히 맡깁니다. 특히 이 저장소는 식 `(2.2)`의 명시적 물리 정규화에 대한 복소 3차체 BCG 타원 감마 추측만을 다루며, 일반 수체 전체에 대한 주장은 하지 않습니다.

## 저장소 구성

- [`CONTENTS.md`](CONTENTS.md) — 논문 절별 결과와 Lean 4 명제 `48`개, `PARI/GP` 인증, 정확 파이썬 검사의 대응 목록.
- [`preprints/complex-cubic-bcg/`](preprints/complex-cubic-bcg/) — 131쪽 LaTeX 원본, 참고문헌, 컴파일된 [`main.pdf`](preprints/complex-cubic-bcg/main.pdf), 빌드 방법.
- [`lean/Hilbert12/`](lean/Hilbert12/) — Lean `v4.36.0` + Mathlib `v4.36.0` 패키지(`21`개 파일, `14,716`줄, `48/48` 통과, `sorry` `0`개, 임의 공리 `0`개), [`formalization.yaml`](lean/Hilbert12/formalization.yaml), 클린 빌드 및 감사 기록.
- [`computations/`](computations/) — 소수점 근사 계산을 쓰지 않는 독립 파이썬 검증기(`verify_paper_calculations.py`, `512`개 검사)와 `PARI/GP 2.19.1` 인증 스크립트·로그(`12/12`).
- [`pipeline/`](pipeline/) — 탐색과 등록을 분리하고, 실패한 접근법도 반례 검증을 거쳐 기록하는 검증 파이프라인 문서와 도구.
- [`history.md`](history.md) — 단계별 검증 이력 요약.

## 검증 현황

| 검증 수단 | 검증 범위 | 기록된 결과 |
|---|---|---|
| Lean 4 (`v4.36.0` + Mathlib `v4.36.0`) | §2.3–§7.1 핵심 증명 사슬, 장애물, 다항식 소거 증명서 `48`개 명제 (`21`개 파일, `14,716`줄) | `48/48` 통과, 경고 `0`, 임의 공리 `0`, 전체 `#print axioms ⊆ {propext, Classical.choice, Quot.sound}` |
| 정확 파이썬 (`verify_paper_calculations.py`) | §1–§11의 정수·유리수 항등식, 유한 탐색, 결합 그래프, 헨젤 근(표준 라이브러리만 사용, 소수점 연산 `0`건) | `512/512` 통과, 변조 대조 시험 `8/8` 적발 |
| `PARI/GP 2.19.1` | 상대 확대체 9건(`bnfcertify=1`, `rnfisabelian=1`, 도체·판별식) 및 2진 좁은 레이 유군 3건 | `12/12` 통과 |
| 원고 본문 전용(미형식화) | 타원 감마 무한곱 오차 한계, 코시 경로 적분(복소 평면 경로 적분과 극점 유수 계산), 고전 유체론·체보타레프 밀도·BCG 정리 3.2 입력, §7.2 최종 조립 | Lean 4에서 임의 공리 없이 명시적 입력 구조체로 분리 |

## 검증 파이프라인

한 번의 AI 출력 결과를 그대로 믿지 않기 위해 탐색과 등록 권한을 분리했습니다. 탐색 작업자는 임시 폴더(`attempts/`)에만 글을 쓸 수 있고 최종 저장소를 수정할 수 없습니다. 독립된 전담 검증자만이 `verified/`, `data/`, `lean/`, `dead_ends/`, `TRAPS.md`, `evidence/`에 등록할 수 있습니다.

특히 **실패한 접근법도 감으로 적지 않고 검증을 통과해야만 등록합니다.** 구체적인 반례와 정상 작동 비교 예시까지 확인된 막다른 길만 `dead_ends/`에 등록되며, 다음 탐색 라운드는 항상 `verified/ + dead_ends/ + TRAPS.md`를 먼저 읽고 시작합니다. 아직 증명되지 않은 수치 단서(`evidence/`)는 증명 입력 순환에서 제외해 추측과 증명이 섞이지 않게 막습니다.

![검증 파이프라인 설계도](pipeline/architecture.svg)

세부 규칙은 [`pipeline/README.md`](pipeline/README.md), 검증된 막다른 길 `25`건은 [`pipeline/dead_ends.md`](pipeline/dead_ends.md), 반복 실수 방지 규칙은 [`pipeline/traps.md`](pipeline/traps.md)에서 확인할 수 있습니다.

## 로컬 재현 방법

### 1. Lean 4 빌드 및 감사 (Lean `v4.36.0`)

```bash
cd lean/Hilbert12
lake exe cache get
lake build
lake env lean Hilbert12/Audit.lean
```

또는 저장소 최상위에서 독립 감사 스크립트를 실행하면 파일 변조 여부(`SHA-256`, 파일이 1바이트라도 바뀌었는지 확인하는 지문값), 한 줄 `100`자 제한, 금지 구문 `0`건, 새 환경 빌드, `48/48` `#print axioms`를 한 번에 검사할 수 있습니다.

```bash
python -B -O -X utf8 pipeline/tools/lean_clean_audit.py \
  --lean-dir lean/Hilbert12 \
  --clean \
  --check-hashes lean/Hilbert12/audits/lean48_clean_report.json
```

### 2. 정확 파이썬 검증 및 코드 검사

```bash
python -B -O -X utf8 computations/verify_paper_calculations.py
python -B -O -X utf8 pipeline/tools/gate_a_audit.py \
  --exact-cert \
  --run computations/verify_paper_calculations.py \
  computations/verify_paper_calculations.py
```

### 3. `PARI/GP` 수체 인증

```bash
cd computations/pari_gp
gp -q < certify_p8_pari.gp
gp -q < certify_p8d_deg18_and_4O.gp
gp -q < certify_p19.gp
```

## 라이선스

- Lean 4 코드 및 검증 스크립트 (`lean/`, `computations/`, `pipeline/tools/`): Apache License 2.0 (Mathlib과 호환되는 공개 소프트웨어 허가서).
- 원고, 문서 및 설계도 (`preprints/`, `*.md`, `pipeline/*.svg`): Creative Commons Attribution 4.0 International (CC BY 4.0, 출처를 밝히면 자유롭게 공유·인용 가능).

자세한 내용은 [`LICENSE`](LICENSE)를 참고하세요.
