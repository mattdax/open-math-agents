import OMAStatements.S_mo_223515
import Mathlib.Data.Nat.ModEq

/- AI-assisted shorter replacement. Original proof: https://github.com/lefttosolve2/open-math-agents/pull/195153. Source: https://mathoverflow.net/questions/223515. Reuse the doubling chain for the 128th and 255th powers instead of maintaining separate chains. -/
open OMA.S_mo_223515

private def testEq (A B : Mat) : Bool :=
  (List.finRange 16).all fun i => (List.finRange 16).all fun j => decide (A i j = B i j)
private theorem testEq_sound (A B : Mat) (h : testEq A B = true) : A = B := by
  apply Matrix.ext
  simpa [testEq,List.all_eq_true] using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem flatRound : toFlat * toTower = 1 := by
  apply testEq_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem towerRound : toTower * toFlat = 1 := by
  apply testEq_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem stepComm : toTower * stepMatrix flatStep = stepMatrix towerStep * toTower := by
  apply testEq_sound
  decide +kernel

private def b2 : Mat := cols ![0x4,0x8,0x10,0x20,0x40,0x80,0x1d,0x3a,
  0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x1d00,0x3a00]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem b2Mul : (stepMatrix baseStep) * (stepMatrix baseStep) = b2 := by
  apply testEq_sound
  decide +kernel

private theorem b2Pow : (stepMatrix baseStep)^2 = b2 := by
  calc
    _ = (stepMatrix baseStep)^1 * (stepMatrix baseStep)^1 := pow_add _ 1 1
    _ = b2 := by rw [pow_one]; exact b2Mul

private def b4 : Mat := cols ![0x10,0x20,0x40,0x80,0x1d,0x3a,0x74,0xe8,
  0x1000,0x2000,0x4000,0x8000,0x1d00,0x3a00,0x7400,0xe800]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem b4Mul : b2 * b2 = b4 := by
  apply testEq_sound
  decide +kernel

private theorem b4Pow : (stepMatrix baseStep)^4 = b4 := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, b2Pow]
  exact b4Mul

private def b8 : Mat := cols ![0x1d,0x3a,0x74,0xe8,0xcd,0x87,0x13,0x26,
  0x1d00,0x3a00,0x7400,0xe800,0xcd00,0x8700,0x1300,0x2600]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem b8Mul : b4 * b4 = b8 := by
  apply testEq_sound
  decide +kernel

private theorem b8Pow : (stepMatrix baseStep)^8 = b8 := by
  rw [show (8 : ℕ) = 4 + 4 from rfl, pow_add, b4Pow]
  exact b8Mul

private def b16 : Mat := cols ![0x4c,0x98,0x2d,0x5a,0xb4,0x75,0xea,0xc9,
  0x4c00,0x9800,0x2d00,0x5a00,0xb400,0x7500,0xea00,0xc900]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem b16Mul : b8 * b8 = b16 := by
  apply testEq_sound
  decide +kernel

private theorem b16Pow : (stepMatrix baseStep)^16 = b16 := by
  calc
    _ = (stepMatrix baseStep)^8 * (stepMatrix baseStep)^8 := pow_add _ 8 8
    _ = b16 := by rw [b8Pow]; exact b16Mul

private def b32 : Mat := cols ![0x9d,0x27,0x4e,0x9c,0x25,0x4a,0x94,0x35,
  0x9d00,0x2700,0x4e00,0x9c00,0x2500,0x4a00,0x9400,0x3500]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem b32Mul : b16 * b16 = b32 := by
  apply testEq_sound
  decide +kernel

private theorem b32Pow : (stepMatrix baseStep)^32 = b32 := by
  rw [show (32 : ℕ) = 16 + 16 from rfl, pow_add, b16Pow]
  exact b32Mul

private def b64 : Mat := cols ![0x5f,0xbe,0x61,0xc2,0x99,0x2f,0x5e,0xbc,
  0x5f00,0xbe00,0x6100,0xc200,0x9900,0x2f00,0x5e00,0xbc00]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem b64Mul : b32 * b32 = b64 := by
  apply testEq_sound
  decide +kernel

private theorem b64Pow : (stepMatrix baseStep)^64 = b64 := by
  rw [show (64 : ℕ) = 32 + 32 from rfl, pow_add, b32Pow]
  exact b64Mul

private def b128 : Mat := cols ![0x85,0x17,0x2e,0x5c,0xb8,0x6d,0xda,0xa9,
  0x8500,0x1700,0x2e00,0x5c00,0xb800,0x6d00,0xda00,0xa900]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem b128Mul : b64 * b64 = b128 := by
  apply testEq_sound
  decide +kernel

private theorem b128Pow : (stepMatrix baseStep)^128 = b128 := by
  rw [show (128 : ℕ) = 64 + 64 from rfl, pow_add, b64Pow]
  exact b128Mul

private def b192 : Mat := cols ![0x82,0x19,0x32,0x64,0xc8,0x8d,0x7,0xe,
  0x8200,0x1900,0x3200,0x6400,0xc800,0x8d00,0x700,0xe00]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem b192Mul : b128 * b64 = b192 := by
  apply testEq_sound
  decide +kernel

private theorem b192Pow : (stepMatrix baseStep)^192 = b192 := by
  rw [show (192 : ℕ) = 128 + 64 from rfl, pow_add, b128Pow, b64Pow]
  exact b192Mul

private def b224 : Mat := cols ![0x12,0x24,0x48,0x90,0x3d,0x7a,0xf4,0xf5,
  0x1200,0x2400,0x4800,0x9000,0x3d00,0x7a00,0xf400,0xf500]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem b224Mul : b192 * b32 = b224 := by
  apply testEq_sound
  decide +kernel

private theorem b224Pow : (stepMatrix baseStep)^224 = b224 := by
  rw [show (224 : ℕ) = 192 + 32 from rfl, pow_add, b192Pow, b32Pow]
  exact b224Mul

private def b240 : Mat := cols ![0x2c,0x58,0xb0,0x7d,0xfa,0xe9,0xcf,0x83,
  0x2c00,0x5800,0xb000,0x7d00,0xfa00,0xe900,0xcf00,0x8300]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem b240Mul : b224 * b16 = b240 := by
  apply testEq_sound
  decide +kernel

private theorem b240Pow : (stepMatrix baseStep)^240 = b240 := by
  rw [show (240 : ℕ) = 224 + 16 from rfl, pow_add, b224Pow, b16Pow]
  exact b240Mul

private def b248 : Mat := cols ![0x1b,0x36,0x6c,0xd8,0xad,0x47,0x8e,0x1,
  0x1b00,0x3600,0x6c00,0xd800,0xad00,0x4700,0x8e00,0x100]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem b248Mul : b240 * b8 = b248 := by
  apply testEq_sound
  decide +kernel

private theorem b248Pow : (stepMatrix baseStep)^248 = b248 := by
  rw [show (248 : ℕ) = 240 + 8 from rfl, pow_add, b240Pow, b8Pow]
  exact b248Mul

private def b252 : Mat := cols ![0xad,0x47,0x8e,0x1,0x2,0x4,0x8,0x10,
  0xad00,0x4700,0x8e00,0x100,0x200,0x400,0x800,0x1000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem b252Mul : b248 * b4 = b252 := by
  apply testEq_sound
  decide +kernel

private theorem b252Pow : (stepMatrix baseStep)^252 = b252 := by
  rw [show (252 : ℕ) = 248 + 4 from rfl, pow_add, b248Pow, b4Pow]
  exact b252Mul

private def b254 : Mat := cols ![0x8e,0x1,0x2,0x4,0x8,0x10,0x20,0x40,
  0x8e00,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem b254Mul : b252 * b2 = b254 := by
  apply testEq_sound
  decide +kernel

private theorem b254Pow : (stepMatrix baseStep)^254 = b254 := by
  rw [show (254 : ℕ) = 252 + 2 from rfl, pow_add, b252Pow, b2Pow]
  exact b254Mul

private def g2 : Mat := cols ![0x372,0x6e4,0xcd5,0x18b7,0x3073,0x60e6,0xc0d1,0x9dbf,
  0x7703,0xee06,0xc10c,0x9f18,0x2330,0x4660,0x8cc0,0x59d]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem g2Mul : (stepMatrix towerStep) * (stepMatrix towerStep) = g2 := by
  apply testEq_sound
  decide +kernel

private theorem g2Pow : (stepMatrix towerStep)^2 = g2 := by
  calc
    _ = (stepMatrix towerStep)^1 * (stepMatrix towerStep)^1 := pow_add (stepMatrix towerStep) 1 1
    _ = g2 := by rw [pow_one]; exact g2Mul

private def g4 : Mat := cols ![0xfa5,0x1e57,0x3cae,0x7841,0xf082,0xfd19,0xe732,0xd364,
  0xb40f,0x751e,0xea3c,0xc978,0x8ff0,0x3fd,0x6e7,0xcd3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem g4Mul : g2 * g2 = g4 := by
  apply testEq_sound
  decide +kernel

private theorem g4Pow : (stepMatrix towerStep)^4 = g4 := by
  rw [show (4 : ℕ) = 2 + 2 from rfl]
  rw [pow_add, g2Pow]
  exact g4Mul

private def g8 : Mat := cols ![0xff23,0xe346,0xdb8c,0xab05,0x4b0a,0x9614,0x3128,0x6250,
  0x3fff,0x7ee3,0xfcdb,0xe5ab,0xd74b,0xb396,0x7b31,0xf662]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem g8Mul : g4 * g4 = g8 := by
  apply testEq_sound
  decide +kernel

private theorem g8Pow : (stepMatrix towerStep)^8 = g8 := by
  rw [show (8 : ℕ) = 4 + 4 from rfl]
  rw [pow_add, g4Pow]
  exact g8Mul

private def g16 : Mat := cols ![0x3b93,0x763b,0xec76,0xc5ec,0x97c5,0x3397,0x6633,0xcc66,
  0xde3b,0xa176,0x5fec,0xbec5,0x6197,0xc233,0x9966,0x2fcc]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem g16Mul : g8 * g8 = g16 := by
  apply testEq_sound
  decide +kernel

private theorem g16Pow : (stepMatrix towerStep)^16 = g16 := by
  calc
    _ = (stepMatrix towerStep)^8 * (stepMatrix towerStep)^8 := pow_add (stepMatrix towerStep) 8 8
    _ = g16 := by rw [g8Pow]; exact g16Mul

private def g32 : Mat := cols ![0x7427,0xe84e,0xcd9c,0x8725,0x134a,0x2694,0x4c35,0x986a,
  0xbb74,0x6be8,0xd6cd,0xb187,0x7f13,0xfe26,0xe14c,0xdf98]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem g32Mul : g16 * g16 = g32 := by
  apply testEq_sound
  decide +kernel

private theorem g32Pow : (stepMatrix towerStep)^32 = g32 := by
  rw [show (32 : ℕ) = 16 + 16 from rfl]
  rw [pow_add, g16Pow]
  exact g32Mul

private def g64 : Mat := cols ![0xc1d5,0x9fb7,0x2373,0x46e6,0x8cd1,0x5bf,0xa63,0x14c6,
  0x8bc1,0xb9f,0x1623,0x2c46,0x588c,0xb005,0x7d0a,0xfa14]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem g64Mul : g32 * g32 = g64 := by
  apply testEq_sound
  decide +kernel

private theorem g64Pow : (stepMatrix towerStep)^64 = g64 := by
  rw [show (64 : ℕ) = 32 + 32 from rfl]
  rw [pow_add, g32Pow]
  exact g64Mul

private def g128 : Mat := cols ![0x7c0d,0xf81a,0xed34,0xc768,0x93d0,0x3bbd,0x7667,0xecce,
  0x897c,0xff8,0x1eed,0x3cc7,0x7893,0xf03b,0xfd76,0xe7ec]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem g128Mul : g64 * g64 = g128 := by
  apply testEq_sound
  decide +kernel

private theorem g128Pow : (stepMatrix towerStep)^128 = g128 := by
  rw [show (128 : ℕ) = 64 + 64 from rfl]
  rw [pow_add, g64Pow]
  exact g128Mul

private def g256 : Mat := cols ![0x1a5,0x257,0x4ae,0x841,0x1082,0x2019,0x4032,0x8064,
  0xa601,0x5102,0xa204,0x5908,0xb210,0x7920,0xf240,0xf980]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem g256Mul : g128 * g128 = g256 := by
  apply testEq_sound
  decide +kernel

private theorem g256Pow : (stepMatrix towerStep)^256 = g256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl]
  rw [pow_add, g128Pow]
  exact g256Mul

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem b255Mul : b254 * (stepMatrix baseStep) = 1 := by
  apply testEq_sound
  decide +kernel

private theorem basePeriod : (stepMatrix baseStep)^255 = 1 := by
  rw [show (255 : ℕ) = 254 + 1 from rfl, pow_add, b254Pow, pow_one]
  exact b255Mul

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem g257Mul : g256 * (stepMatrix towerStep) = b128 := by
  apply testEq_sound
  decide +kernel

private theorem giant : (stepMatrix towerStep)^257 = (stepMatrix baseStep)^128 := by
  rw [show (257 : ℕ) = 256 + 1 from rfl, pow_add, g256Pow, pow_one, b128Pow]
  exact g257Mul

theorem OMA.solution : type_of% @OMA.S_mo_223515.main := by
  refine ⟨flatRound,towerRound,?_,?_⟩
  · intro e
    induction e with
    | zero => simp
    | succ e ih => simp only [pow_succ]; rw [← mul_assoc, ih, mul_assoc, stepComm, ← mul_assoc]
  · intro e he
    constructor
    · calc
        _ = (stepMatrix towerStep)^(257*(e/257) + e%257) := by rw [Nat.div_add_mod]
        _ = (stepMatrix baseStep)^(128*(e/257)) * _ := by rw [pow_add,pow_mul,giant,pow_mul]
        _ = _ := by
          let t := 128*(e/257)
          have split : (stepMatrix baseStep)^t = (stepMatrix baseStep)^(255*(t/255)+t%255) := by rw [Nat.div_add_mod]
          rw [pow_add, pow_mul (stepMatrix baseStep) 255,basePeriod,one_pow,one_mul] at split
          rw [show (stepMatrix baseStep)^(128*(e/257)) = _ from split]
    · omega
