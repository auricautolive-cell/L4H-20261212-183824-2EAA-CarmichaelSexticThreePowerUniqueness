import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.CarmichaelNumber

def sexticValue (n : ℕ) : ℕ := 729 * 2^n + 1

def sexticDependentCandidate (n : ℕ) : ℕ :=
  if n % 3 = 0 then 9 * 2^(n / 3) + 1 else 1

def sexticOrderGcd (n s : ℕ) : ℕ :=
  let v := 3^s
  if v ≤ 10*n then
    let u := v * 2^(Nat.log2 (10*n / v))
    Nat.gcd (sexticValue n) (2^u - 1)
  else 1

def sexticCover (n : ℕ) : ℕ :=
  (5 * 17 * 257) * sexticDependentCandidate n *
    ((List.range 7).map (sexticOrderGcd n)).prod

theorem sextic_cover_at_six : sexticValue 6 ∣ sexticCover 6 := by decide +kernel


private theorem check_1 :
    ∀ i : Fin 128, (1 + i.val = 6) ∨
      ¬ sexticValue (1 + i.val) ∣ sexticCover (1 + i.val) := by
  decide +kernel

private theorem check_129 :
    ∀ i : Fin 128, (129 + i.val = 6) ∨
      ¬ sexticValue (129 + i.val) ∣ sexticCover (129 + i.val) := by
  decide +kernel

private theorem check_257 :
    ∀ i : Fin 128, (257 + i.val = 6) ∨
      ¬ sexticValue (257 + i.val) ∣ sexticCover (257 + i.val) := by
  decide +kernel

private theorem check_385 :
    ∀ i : Fin 128, (385 + i.val = 6) ∨
      ¬ sexticValue (385 + i.val) ∣ sexticCover (385 + i.val) := by
  decide +kernel

private theorem check_513 :
    ∀ i : Fin 128, (513 + i.val = 6) ∨
      ¬ sexticValue (513 + i.val) ∣ sexticCover (513 + i.val) := by
  decide +kernel

private theorem check_641 :
    ∀ i : Fin 128, (641 + i.val = 6) ∨
      ¬ sexticValue (641 + i.val) ∣ sexticCover (641 + i.val) := by
  decide +kernel

private theorem check_769 :
    ∀ i : Fin 128, (769 + i.val = 6) ∨
      ¬ sexticValue (769 + i.val) ∣ sexticCover (769 + i.val) := by
  decide +kernel

private theorem check_897 :
    ∀ i : Fin 128, (897 + i.val = 6) ∨
      ¬ sexticValue (897 + i.val) ∣ sexticCover (897 + i.val) := by
  decide +kernel

private theorem check_1025 :
    ∀ i : Fin 128, (1025 + i.val = 6) ∨
      ¬ sexticValue (1025 + i.val) ∣ sexticCover (1025 + i.val) := by
  decide +kernel

private theorem check_1153 :
    ∀ i : Fin 128, (1153 + i.val = 6) ∨
      ¬ sexticValue (1153 + i.val) ∣ sexticCover (1153 + i.val) := by
  decide +kernel

private theorem check_1281 :
    ∀ i : Fin 128, (1281 + i.val = 6) ∨
      ¬ sexticValue (1281 + i.val) ∣ sexticCover (1281 + i.val) := by
  decide +kernel

private theorem check_1409 :
    ∀ i : Fin 128, (1409 + i.val = 6) ∨
      ¬ sexticValue (1409 + i.val) ∣ sexticCover (1409 + i.val) := by
  decide +kernel

private theorem check_1537 :
    ∀ i : Fin 128, (1537 + i.val = 6) ∨
      ¬ sexticValue (1537 + i.val) ∣ sexticCover (1537 + i.val) := by
  decide +kernel

private theorem check_1665 :
    ∀ i : Fin 128, (1665 + i.val = 6) ∨
      ¬ sexticValue (1665 + i.val) ∣ sexticCover (1665 + i.val) := by
  decide +kernel

private theorem check_1793 :
    ∀ i : Fin 128, (1793 + i.val = 6) ∨
      ¬ sexticValue (1793 + i.val) ∣ sexticCover (1793 + i.val) := by
  decide +kernel

private theorem check_1921 :
    ∀ i : Fin 128, (1921 + i.val = 6) ∨
      ¬ sexticValue (1921 + i.val) ∣ sexticCover (1921 + i.val) := by
  decide +kernel

private theorem check_2049 :
    ∀ i : Fin 128, (2049 + i.val = 6) ∨
      ¬ sexticValue (2049 + i.val) ∣ sexticCover (2049 + i.val) := by
  decide +kernel

private theorem check_2177 :
    ∀ i : Fin 128, (2177 + i.val = 6) ∨
      ¬ sexticValue (2177 + i.val) ∣ sexticCover (2177 + i.val) := by
  decide +kernel

private theorem check_2305 :
    ∀ i : Fin 128, (2305 + i.val = 6) ∨
      ¬ sexticValue (2305 + i.val) ∣ sexticCover (2305 + i.val) := by
  decide +kernel

private theorem check_2433 :
    ∀ i : Fin 128, (2433 + i.val = 6) ∨
      ¬ sexticValue (2433 + i.val) ∣ sexticCover (2433 + i.val) := by
  decide +kernel

private theorem check_2561 :
    ∀ i : Fin 128, (2561 + i.val = 6) ∨
      ¬ sexticValue (2561 + i.val) ∣ sexticCover (2561 + i.val) := by
  decide +kernel

private theorem check_2689 :
    ∀ i : Fin 128, (2689 + i.val = 6) ∨
      ¬ sexticValue (2689 + i.val) ∣ sexticCover (2689 + i.val) := by
  decide +kernel

private theorem check_2817 :
    ∀ i : Fin 128, (2817 + i.val = 6) ∨
      ¬ sexticValue (2817 + i.val) ∣ sexticCover (2817 + i.val) := by
  decide +kernel

private theorem check_2945 :
    ∀ i : Fin 128, (2945 + i.val = 6) ∨
      ¬ sexticValue (2945 + i.val) ∣ sexticCover (2945 + i.val) := by
  decide +kernel

private theorem check_3073 :
    ∀ i : Fin 128, (3073 + i.val = 6) ∨
      ¬ sexticValue (3073 + i.val) ∣ sexticCover (3073 + i.val) := by
  decide +kernel

private theorem check_3201 :
    ∀ i : Fin 128, (3201 + i.val = 6) ∨
      ¬ sexticValue (3201 + i.val) ∣ sexticCover (3201 + i.val) := by
  decide +kernel

private theorem check_3329 :
    ∀ i : Fin 128, (3329 + i.val = 6) ∨
      ¬ sexticValue (3329 + i.val) ∣ sexticCover (3329 + i.val) := by
  decide +kernel

private theorem check_3457 :
    ∀ i : Fin 128, (3457 + i.val = 6) ∨
      ¬ sexticValue (3457 + i.val) ∣ sexticCover (3457 + i.val) := by
  decide +kernel

private theorem check_3585 :
    ∀ i : Fin 128, (3585 + i.val = 6) ∨
      ¬ sexticValue (3585 + i.val) ∣ sexticCover (3585 + i.val) := by
  decide +kernel

private theorem check_3713 :
    ∀ i : Fin 128, (3713 + i.val = 6) ∨
      ¬ sexticValue (3713 + i.val) ∣ sexticCover (3713 + i.val) := by
  decide +kernel

private theorem check_3841 :
    ∀ i : Fin 128, (3841 + i.val = 6) ∨
      ¬ sexticValue (3841 + i.val) ∣ sexticCover (3841 + i.val) := by
  decide +kernel

private theorem check_3969 :
    ∀ i : Fin 128, (3969 + i.val = 6) ∨
      ¬ sexticValue (3969 + i.val) ∣ sexticCover (3969 + i.val) := by
  decide +kernel

private theorem check_4097 :
    ∀ i : Fin 128, (4097 + i.val = 6) ∨
      ¬ sexticValue (4097 + i.val) ∣ sexticCover (4097 + i.val) := by
  decide +kernel

private theorem check_4225 :
    ∀ i : Fin 128, (4225 + i.val = 6) ∨
      ¬ sexticValue (4225 + i.val) ∣ sexticCover (4225 + i.val) := by
  decide +kernel

private theorem check_4353 :
    ∀ i : Fin 128, (4353 + i.val = 6) ∨
      ¬ sexticValue (4353 + i.val) ∣ sexticCover (4353 + i.val) := by
  decide +kernel

private theorem check_4481 :
    ∀ i : Fin 128, (4481 + i.val = 6) ∨
      ¬ sexticValue (4481 + i.val) ∣ sexticCover (4481 + i.val) := by
  decide +kernel

private theorem check_4609 :
    ∀ i : Fin 128, (4609 + i.val = 6) ∨
      ¬ sexticValue (4609 + i.val) ∣ sexticCover (4609 + i.val) := by
  decide +kernel

private theorem check_4737 :
    ∀ i : Fin 128, (4737 + i.val = 6) ∨
      ¬ sexticValue (4737 + i.val) ∣ sexticCover (4737 + i.val) := by
  decide +kernel

private theorem check_4865 :
    ∀ i : Fin 128, (4865 + i.val = 6) ∨
      ¬ sexticValue (4865 + i.val) ∣ sexticCover (4865 + i.val) := by
  decide +kernel

private theorem check_4993 :
    ∀ i : Fin 128, (4993 + i.val = 6) ∨
      ¬ sexticValue (4993 + i.val) ∣ sexticCover (4993 + i.val) := by
  decide +kernel

private theorem check_5121 :
    ∀ i : Fin 128, (5121 + i.val = 6) ∨
      ¬ sexticValue (5121 + i.val) ∣ sexticCover (5121 + i.val) := by
  decide +kernel

private theorem check_5249 :
    ∀ i : Fin 128, (5249 + i.val = 6) ∨
      ¬ sexticValue (5249 + i.val) ∣ sexticCover (5249 + i.val) := by
  decide +kernel

private theorem check_5377 :
    ∀ i : Fin 128, (5377 + i.val = 6) ∨
      ¬ sexticValue (5377 + i.val) ∣ sexticCover (5377 + i.val) := by
  decide +kernel

private theorem check_5505 :
    ∀ i : Fin 128, (5505 + i.val = 6) ∨
      ¬ sexticValue (5505 + i.val) ∣ sexticCover (5505 + i.val) := by
  decide +kernel

private theorem check_5633 :
    ∀ i : Fin 128, (5633 + i.val = 6) ∨
      ¬ sexticValue (5633 + i.val) ∣ sexticCover (5633 + i.val) := by
  decide +kernel

private theorem check_5761 :
    ∀ i : Fin 128, (5761 + i.val = 6) ∨
      ¬ sexticValue (5761 + i.val) ∣ sexticCover (5761 + i.val) := by
  decide +kernel

private theorem check_5889 :
    ∀ i : Fin 128, (5889 + i.val = 6) ∨
      ¬ sexticValue (5889 + i.val) ∣ sexticCover (5889 + i.val) := by
  decide +kernel

private theorem check_6017 :
    ∀ i : Fin 128, (6017 + i.val = 6) ∨
      ¬ sexticValue (6017 + i.val) ∣ sexticCover (6017 + i.val) := by
  decide +kernel

private theorem check_6145 :
    ∀ i : Fin 128, (6145 + i.val = 6) ∨
      ¬ sexticValue (6145 + i.val) ∣ sexticCover (6145 + i.val) := by
  decide +kernel

private theorem check_6273 :
    ∀ i : Fin 128, (6273 + i.val = 6) ∨
      ¬ sexticValue (6273 + i.val) ∣ sexticCover (6273 + i.val) := by
  decide +kernel

private theorem check_6401 :
    ∀ i : Fin 128, (6401 + i.val = 6) ∨
      ¬ sexticValue (6401 + i.val) ∣ sexticCover (6401 + i.val) := by
  decide +kernel

private theorem check_6529 :
    ∀ i : Fin 128, (6529 + i.val = 6) ∨
      ¬ sexticValue (6529 + i.val) ∣ sexticCover (6529 + i.val) := by
  decide +kernel

private theorem check_6657 :
    ∀ i : Fin 128, (6657 + i.val = 6) ∨
      ¬ sexticValue (6657 + i.val) ∣ sexticCover (6657 + i.val) := by
  decide +kernel

private theorem check_6785 :
    ∀ i : Fin 128, (6785 + i.val = 6) ∨
      ¬ sexticValue (6785 + i.val) ∣ sexticCover (6785 + i.val) := by
  decide +kernel

private theorem check_6913 :
    ∀ i : Fin 128, (6913 + i.val = 6) ∨
      ¬ sexticValue (6913 + i.val) ∣ sexticCover (6913 + i.val) := by
  decide +kernel

private theorem check_7041 :
    ∀ i : Fin 128, (7041 + i.val = 6) ∨
      ¬ sexticValue (7041 + i.val) ∣ sexticCover (7041 + i.val) := by
  decide +kernel

private theorem check_7169 :
    ∀ i : Fin 128, (7169 + i.val = 6) ∨
      ¬ sexticValue (7169 + i.val) ∣ sexticCover (7169 + i.val) := by
  decide +kernel

private theorem check_7297 :
    ∀ i : Fin 128, (7297 + i.val = 6) ∨
      ¬ sexticValue (7297 + i.val) ∣ sexticCover (7297 + i.val) := by
  decide +kernel

private theorem check_7425 :
    ∀ i : Fin 128, (7425 + i.val = 6) ∨
      ¬ sexticValue (7425 + i.val) ∣ sexticCover (7425 + i.val) := by
  decide +kernel

private theorem check_7553 :
    ∀ i : Fin 128, (7553 + i.val = 6) ∨
      ¬ sexticValue (7553 + i.val) ∣ sexticCover (7553 + i.val) := by
  decide +kernel

private theorem check_7681 :
    ∀ i : Fin 128, (7681 + i.val = 6) ∨
      ¬ sexticValue (7681 + i.val) ∣ sexticCover (7681 + i.val) := by
  decide +kernel

private theorem check_7809 :
    ∀ i : Fin 128, (7809 + i.val = 6) ∨
      ¬ sexticValue (7809 + i.val) ∣ sexticCover (7809 + i.val) := by
  decide +kernel

private theorem check_7937 :
    ∀ i : Fin 128, (7937 + i.val = 6) ∨
      ¬ sexticValue (7937 + i.val) ∣ sexticCover (7937 + i.val) := by
  decide +kernel

private theorem check_8065 :
    ∀ i : Fin 128, (8065 + i.val = 6) ∨
      ¬ sexticValue (8065 + i.val) ∣ sexticCover (8065 + i.val) := by
  decide +kernel

private theorem check_8193 :
    ∀ i : Fin 128, (8193 + i.val = 6) ∨
      ¬ sexticValue (8193 + i.val) ∣ sexticCover (8193 + i.val) := by
  decide +kernel

private theorem check_8321 :
    ∀ i : Fin 128, (8321 + i.val = 6) ∨
      ¬ sexticValue (8321 + i.val) ∣ sexticCover (8321 + i.val) := by
  decide +kernel

private theorem check_8449 :
    ∀ i : Fin 128, (8449 + i.val = 6) ∨
      ¬ sexticValue (8449 + i.val) ∣ sexticCover (8449 + i.val) := by
  decide +kernel

private theorem check_8577 :
    ∀ i : Fin 128, (8577 + i.val = 6) ∨
      ¬ sexticValue (8577 + i.val) ∣ sexticCover (8577 + i.val) := by
  decide +kernel

private theorem check_8705 :
    ∀ i : Fin 128, (8705 + i.val = 6) ∨
      ¬ sexticValue (8705 + i.val) ∣ sexticCover (8705 + i.val) := by
  decide +kernel

private theorem check_8833 :
    ∀ i : Fin 128, (8833 + i.val = 6) ∨
      ¬ sexticValue (8833 + i.val) ∣ sexticCover (8833 + i.val) := by
  decide +kernel

private theorem check_8961 :
    ∀ i : Fin 128, (8961 + i.val = 6) ∨
      ¬ sexticValue (8961 + i.val) ∣ sexticCover (8961 + i.val) := by
  decide +kernel

private theorem check_9089 :
    ∀ i : Fin 128, (9089 + i.val = 6) ∨
      ¬ sexticValue (9089 + i.val) ∣ sexticCover (9089 + i.val) := by
  decide +kernel

private theorem check_9217 :
    ∀ i : Fin 128, (9217 + i.val = 6) ∨
      ¬ sexticValue (9217 + i.val) ∣ sexticCover (9217 + i.val) := by
  decide +kernel

private theorem check_9345 :
    ∀ i : Fin 128, (9345 + i.val = 6) ∨
      ¬ sexticValue (9345 + i.val) ∣ sexticCover (9345 + i.val) := by
  decide +kernel

private theorem check_9473 :
    ∀ i : Fin 128, (9473 + i.val = 6) ∨
      ¬ sexticValue (9473 + i.val) ∣ sexticCover (9473 + i.val) := by
  decide +kernel

private theorem check_9601 :
    ∀ i : Fin 128, (9601 + i.val = 6) ∨
      ¬ sexticValue (9601 + i.val) ∣ sexticCover (9601 + i.val) := by
  decide +kernel

private theorem check_9729 :
    ∀ i : Fin 128, (9729 + i.val = 6) ∨
      ¬ sexticValue (9729 + i.val) ∣ sexticCover (9729 + i.val) := by
  decide +kernel

private theorem check_9857 :
    ∀ i : Fin 128, (9857 + i.val = 6) ∨
      ¬ sexticValue (9857 + i.val) ∣ sexticCover (9857 + i.val) := by
  decide +kernel

private theorem check_9985 :
    ∀ i : Fin 128, (9985 + i.val = 6) ∨
      ¬ sexticValue (9985 + i.val) ∣ sexticCover (9985 + i.val) := by
  decide +kernel

private theorem check_10113 :
    ∀ i : Fin 128, (10113 + i.val = 6) ∨
      ¬ sexticValue (10113 + i.val) ∣ sexticCover (10113 + i.val) := by
  decide +kernel

private theorem check_10241 :
    ∀ i : Fin 128, (10241 + i.val = 6) ∨
      ¬ sexticValue (10241 + i.val) ∣ sexticCover (10241 + i.val) := by
  decide +kernel

private theorem check_10369 :
    ∀ i : Fin 128, (10369 + i.val = 6) ∨
      ¬ sexticValue (10369 + i.val) ∣ sexticCover (10369 + i.val) := by
  decide +kernel

private theorem check_10497 :
    ∀ i : Fin 128, (10497 + i.val = 6) ∨
      ¬ sexticValue (10497 + i.val) ∣ sexticCover (10497 + i.val) := by
  decide +kernel

private theorem check_10625 :
    ∀ i : Fin 128, (10625 + i.val = 6) ∨
      ¬ sexticValue (10625 + i.val) ∣ sexticCover (10625 + i.val) := by
  decide +kernel

private theorem check_10753 :
    ∀ i : Fin 128, (10753 + i.val = 6) ∨
      ¬ sexticValue (10753 + i.val) ∣ sexticCover (10753 + i.val) := by
  decide +kernel

private theorem check_10881 :
    ∀ i : Fin 128, (10881 + i.val = 6) ∨
      ¬ sexticValue (10881 + i.val) ∣ sexticCover (10881 + i.val) := by
  decide +kernel

private theorem check_11009 :
    ∀ i : Fin 128, (11009 + i.val = 6) ∨
      ¬ sexticValue (11009 + i.val) ∣ sexticCover (11009 + i.val) := by
  decide +kernel

private theorem check_11137 :
    ∀ i : Fin 128, (11137 + i.val = 6) ∨
      ¬ sexticValue (11137 + i.val) ∣ sexticCover (11137 + i.val) := by
  decide +kernel

private theorem check_11265 :
    ∀ i : Fin 128, (11265 + i.val = 6) ∨
      ¬ sexticValue (11265 + i.val) ∣ sexticCover (11265 + i.val) := by
  decide +kernel

private theorem check_11393 :
    ∀ i : Fin 128, (11393 + i.val = 6) ∨
      ¬ sexticValue (11393 + i.val) ∣ sexticCover (11393 + i.val) := by
  decide +kernel

private theorem check_11521 :
    ∀ i : Fin 128, (11521 + i.val = 6) ∨
      ¬ sexticValue (11521 + i.val) ∣ sexticCover (11521 + i.val) := by
  decide +kernel

private theorem check_11649 :
    ∀ i : Fin 128, (11649 + i.val = 6) ∨
      ¬ sexticValue (11649 + i.val) ∣ sexticCover (11649 + i.val) := by
  decide +kernel

private theorem check_11777 :
    ∀ i : Fin 128, (11777 + i.val = 6) ∨
      ¬ sexticValue (11777 + i.val) ∣ sexticCover (11777 + i.val) := by
  decide +kernel

private theorem check_11905 :
    ∀ i : Fin 128, (11905 + i.val = 6) ∨
      ¬ sexticValue (11905 + i.val) ∣ sexticCover (11905 + i.val) := by
  decide +kernel

private theorem check_12033 :
    ∀ i : Fin 128, (12033 + i.val = 6) ∨
      ¬ sexticValue (12033 + i.val) ∣ sexticCover (12033 + i.val) := by
  decide +kernel

private theorem check_12161 :
    ∀ i : Fin 128, (12161 + i.val = 6) ∨
      ¬ sexticValue (12161 + i.val) ∣ sexticCover (12161 + i.val) := by
  decide +kernel

private theorem check_12289 :
    ∀ i : Fin 128, (12289 + i.val = 6) ∨
      ¬ sexticValue (12289 + i.val) ∣ sexticCover (12289 + i.val) := by
  decide +kernel

private theorem check_12417 :
    ∀ i : Fin 128, (12417 + i.val = 6) ∨
      ¬ sexticValue (12417 + i.val) ∣ sexticCover (12417 + i.val) := by
  decide +kernel

private theorem check_12545 :
    ∀ i : Fin 128, (12545 + i.val = 6) ∨
      ¬ sexticValue (12545 + i.val) ∣ sexticCover (12545 + i.val) := by
  decide +kernel

private theorem check_12673 :
    ∀ i : Fin 128, (12673 + i.val = 6) ∨
      ¬ sexticValue (12673 + i.val) ∣ sexticCover (12673 + i.val) := by
  decide +kernel

private theorem check_12801 :
    ∀ i : Fin 128, (12801 + i.val = 6) ∨
      ¬ sexticValue (12801 + i.val) ∣ sexticCover (12801 + i.val) := by
  decide +kernel

private theorem check_12929 :
    ∀ i : Fin 128, (12929 + i.val = 6) ∨
      ¬ sexticValue (12929 + i.val) ∣ sexticCover (12929 + i.val) := by
  decide +kernel

private theorem check_13057 :
    ∀ i : Fin 128, (13057 + i.val = 6) ∨
      ¬ sexticValue (13057 + i.val) ∣ sexticCover (13057 + i.val) := by
  decide +kernel

private theorem check_13185 :
    ∀ i : Fin 128, (13185 + i.val = 6) ∨
      ¬ sexticValue (13185 + i.val) ∣ sexticCover (13185 + i.val) := by
  decide +kernel

private theorem check_13313 :
    ∀ i : Fin 128, (13313 + i.val = 6) ∨
      ¬ sexticValue (13313 + i.val) ∣ sexticCover (13313 + i.val) := by
  decide +kernel

private theorem check_13441 :
    ∀ i : Fin 128, (13441 + i.val = 6) ∨
      ¬ sexticValue (13441 + i.val) ∣ sexticCover (13441 + i.val) := by
  decide +kernel

private theorem check_13569 :
    ∀ i : Fin 128, (13569 + i.val = 6) ∨
      ¬ sexticValue (13569 + i.val) ∣ sexticCover (13569 + i.val) := by
  decide +kernel

private theorem check_13697 :
    ∀ i : Fin 128, (13697 + i.val = 6) ∨
      ¬ sexticValue (13697 + i.val) ∣ sexticCover (13697 + i.val) := by
  decide +kernel

private theorem check_13825 :
    ∀ i : Fin 128, (13825 + i.val = 6) ∨
      ¬ sexticValue (13825 + i.val) ∣ sexticCover (13825 + i.val) := by
  decide +kernel

private theorem check_13953 :
    ∀ i : Fin 128, (13953 + i.val = 6) ∨
      ¬ sexticValue (13953 + i.val) ∣ sexticCover (13953 + i.val) := by
  decide +kernel

private theorem check_14081 :
    ∀ i : Fin 128, (14081 + i.val = 6) ∨
      ¬ sexticValue (14081 + i.val) ∣ sexticCover (14081 + i.val) := by
  decide +kernel

private theorem check_14209 :
    ∀ i : Fin 128, (14209 + i.val = 6) ∨
      ¬ sexticValue (14209 + i.val) ∣ sexticCover (14209 + i.val) := by
  decide +kernel

private theorem check_14337 :
    ∀ i : Fin 128, (14337 + i.val = 6) ∨
      ¬ sexticValue (14337 + i.val) ∣ sexticCover (14337 + i.val) := by
  decide +kernel

private theorem check_14465 :
    ∀ i : Fin 128, (14465 + i.val = 6) ∨
      ¬ sexticValue (14465 + i.val) ∣ sexticCover (14465 + i.val) := by
  decide +kernel

private theorem check_14593 :
    ∀ i : Fin 128, (14593 + i.val = 6) ∨
      ¬ sexticValue (14593 + i.val) ∣ sexticCover (14593 + i.val) := by
  decide +kernel

private theorem check_14721 :
    ∀ i : Fin 128, (14721 + i.val = 6) ∨
      ¬ sexticValue (14721 + i.val) ∣ sexticCover (14721 + i.val) := by
  decide +kernel

private theorem check_14849 :
    ∀ i : Fin 128, (14849 + i.val = 6) ∨
      ¬ sexticValue (14849 + i.val) ∣ sexticCover (14849 + i.val) := by
  decide +kernel

private theorem check_14977 :
    ∀ i : Fin 128, (14977 + i.val = 6) ∨
      ¬ sexticValue (14977 + i.val) ∣ sexticCover (14977 + i.val) := by
  decide +kernel

private theorem check_15105 :
    ∀ i : Fin 128, (15105 + i.val = 6) ∨
      ¬ sexticValue (15105 + i.val) ∣ sexticCover (15105 + i.val) := by
  decide +kernel

private theorem check_15233 :
    ∀ i : Fin 128, (15233 + i.val = 6) ∨
      ¬ sexticValue (15233 + i.val) ∣ sexticCover (15233 + i.val) := by
  decide +kernel

private theorem check_15361 :
    ∀ i : Fin 128, (15361 + i.val = 6) ∨
      ¬ sexticValue (15361 + i.val) ∣ sexticCover (15361 + i.val) := by
  decide +kernel

private theorem check_15489 :
    ∀ i : Fin 128, (15489 + i.val = 6) ∨
      ¬ sexticValue (15489 + i.val) ∣ sexticCover (15489 + i.val) := by
  decide +kernel

private theorem check_15617 :
    ∀ i : Fin 128, (15617 + i.val = 6) ∨
      ¬ sexticValue (15617 + i.val) ∣ sexticCover (15617 + i.val) := by
  decide +kernel

private theorem check_15745 :
    ∀ i : Fin 128, (15745 + i.val = 6) ∨
      ¬ sexticValue (15745 + i.val) ∣ sexticCover (15745 + i.val) := by
  decide +kernel

private theorem check_15873 :
    ∀ i : Fin 128, (15873 + i.val = 6) ∨
      ¬ sexticValue (15873 + i.val) ∣ sexticCover (15873 + i.val) := by
  decide +kernel

private theorem check_16001 :
    ∀ i : Fin 128, (16001 + i.val = 6) ∨
      ¬ sexticValue (16001 + i.val) ∣ sexticCover (16001 + i.val) := by
  decide +kernel

private theorem check_16129 :
    ∀ i : Fin 128, (16129 + i.val = 6) ∨
      ¬ sexticValue (16129 + i.val) ∣ sexticCover (16129 + i.val) := by
  decide +kernel

private theorem check_16257 :
    ∀ i : Fin 128, (16257 + i.val = 6) ∨
      ¬ sexticValue (16257 + i.val) ∣ sexticCover (16257 + i.val) := by
  decide +kernel

private theorem check_16385 :
    ∀ i : Fin 128, (16385 + i.val = 6) ∨
      ¬ sexticValue (16385 + i.val) ∣ sexticCover (16385 + i.val) := by
  decide +kernel

private theorem check_16513 :
    ∀ i : Fin 128, (16513 + i.val = 6) ∨
      ¬ sexticValue (16513 + i.val) ∣ sexticCover (16513 + i.val) := by
  decide +kernel

private theorem check_16641 :
    ∀ i : Fin 128, (16641 + i.val = 6) ∨
      ¬ sexticValue (16641 + i.val) ∣ sexticCover (16641 + i.val) := by
  decide +kernel

private theorem check_16769 :
    ∀ i : Fin 128, (16769 + i.val = 6) ∨
      ¬ sexticValue (16769 + i.val) ∣ sexticCover (16769 + i.val) := by
  decide +kernel

private theorem check_16897 :
    ∀ i : Fin 128, (16897 + i.val = 6) ∨
      ¬ sexticValue (16897 + i.val) ∣ sexticCover (16897 + i.val) := by
  decide +kernel

private theorem check_17025 :
    ∀ i : Fin 128, (17025 + i.val = 6) ∨
      ¬ sexticValue (17025 + i.val) ∣ sexticCover (17025 + i.val) := by
  decide +kernel

private theorem check_17153 :
    ∀ i : Fin 128, (17153 + i.val = 6) ∨
      ¬ sexticValue (17153 + i.val) ∣ sexticCover (17153 + i.val) := by
  decide +kernel

private theorem check_17281 :
    ∀ i : Fin 128, (17281 + i.val = 6) ∨
      ¬ sexticValue (17281 + i.val) ∣ sexticCover (17281 + i.val) := by
  decide +kernel

private theorem check_17409 :
    ∀ i : Fin 128, (17409 + i.val = 6) ∨
      ¬ sexticValue (17409 + i.val) ∣ sexticCover (17409 + i.val) := by
  decide +kernel

private theorem check_17537 :
    ∀ i : Fin 128, (17537 + i.val = 6) ∨
      ¬ sexticValue (17537 + i.val) ∣ sexticCover (17537 + i.val) := by
  decide +kernel

private theorem check_17665 :
    ∀ i : Fin 128, (17665 + i.val = 6) ∨
      ¬ sexticValue (17665 + i.val) ∣ sexticCover (17665 + i.val) := by
  decide +kernel

private theorem check_17793 :
    ∀ i : Fin 128, (17793 + i.val = 6) ∨
      ¬ sexticValue (17793 + i.val) ∣ sexticCover (17793 + i.val) := by
  decide +kernel

private theorem check_17921 :
    ∀ i : Fin 128, (17921 + i.val = 6) ∨
      ¬ sexticValue (17921 + i.val) ∣ sexticCover (17921 + i.val) := by
  decide +kernel

private theorem check_18049 :
    ∀ i : Fin 128, (18049 + i.val = 6) ∨
      ¬ sexticValue (18049 + i.val) ∣ sexticCover (18049 + i.val) := by
  decide +kernel

private theorem check_18177 :
    ∀ i : Fin 128, (18177 + i.val = 6) ∨
      ¬ sexticValue (18177 + i.val) ∣ sexticCover (18177 + i.val) := by
  decide +kernel

private theorem check_18305 :
    ∀ i : Fin 128, (18305 + i.val = 6) ∨
      ¬ sexticValue (18305 + i.val) ∣ sexticCover (18305 + i.val) := by
  decide +kernel

private theorem check_18433 :
    ∀ i : Fin 128, (18433 + i.val = 6) ∨
      ¬ sexticValue (18433 + i.val) ∣ sexticCover (18433 + i.val) := by
  decide +kernel

private theorem check_18561 :
    ∀ i : Fin 128, (18561 + i.val = 6) ∨
      ¬ sexticValue (18561 + i.val) ∣ sexticCover (18561 + i.val) := by
  decide +kernel

private theorem check_18689 :
    ∀ i : Fin 128, (18689 + i.val = 6) ∨
      ¬ sexticValue (18689 + i.val) ∣ sexticCover (18689 + i.val) := by
  decide +kernel

private theorem check_18817 :
    ∀ i : Fin 128, (18817 + i.val = 6) ∨
      ¬ sexticValue (18817 + i.val) ∣ sexticCover (18817 + i.val) := by
  decide +kernel

private theorem check_18945 :
    ∀ i : Fin 128, (18945 + i.val = 6) ∨
      ¬ sexticValue (18945 + i.val) ∣ sexticCover (18945 + i.val) := by
  decide +kernel

private theorem check_19073 :
    ∀ i : Fin 128, (19073 + i.val = 6) ∨
      ¬ sexticValue (19073 + i.val) ∣ sexticCover (19073 + i.val) := by
  decide +kernel

private theorem check_19201 :
    ∀ i : Fin 128, (19201 + i.val = 6) ∨
      ¬ sexticValue (19201 + i.val) ∣ sexticCover (19201 + i.val) := by
  decide +kernel

private theorem check_19329 :
    ∀ i : Fin 128, (19329 + i.val = 6) ∨
      ¬ sexticValue (19329 + i.val) ∣ sexticCover (19329 + i.val) := by
  decide +kernel

private theorem check_19457 :
    ∀ i : Fin 128, (19457 + i.val = 6) ∨
      ¬ sexticValue (19457 + i.val) ∣ sexticCover (19457 + i.val) := by
  decide +kernel

private theorem check_19585 :
    ∀ i : Fin 128, (19585 + i.val = 6) ∨
      ¬ sexticValue (19585 + i.val) ∣ sexticCover (19585 + i.val) := by
  decide +kernel

private theorem check_19713 :
    ∀ i : Fin 128, (19713 + i.val = 6) ∨
      ¬ sexticValue (19713 + i.val) ∣ sexticCover (19713 + i.val) := by
  decide +kernel

private theorem check_19841 :
    ∀ i : Fin 128, (19841 + i.val = 6) ∨
      ¬ sexticValue (19841 + i.val) ∣ sexticCover (19841 + i.val) := by
  decide +kernel

private theorem check_19969 :
    ∀ i : Fin 128, (19969 + i.val = 6) ∨
      ¬ sexticValue (19969 + i.val) ∣ sexticCover (19969 + i.val) := by
  decide +kernel

private theorem check_20097 :
    ∀ i : Fin 128, (20097 + i.val = 6) ∨
      ¬ sexticValue (20097 + i.val) ∣ sexticCover (20097 + i.val) := by
  decide +kernel

private theorem check_20225 :
    ∀ i : Fin 128, (20225 + i.val = 6) ∨
      ¬ sexticValue (20225 + i.val) ∣ sexticCover (20225 + i.val) := by
  decide +kernel

private theorem check_20353 :
    ∀ i : Fin 128, (20353 + i.val = 6) ∨
      ¬ sexticValue (20353 + i.val) ∣ sexticCover (20353 + i.val) := by
  decide +kernel

private theorem check_20481 :
    ∀ i : Fin 128, (20481 + i.val = 6) ∨
      ¬ sexticValue (20481 + i.val) ∣ sexticCover (20481 + i.val) := by
  decide +kernel

private theorem check_20609 :
    ∀ i : Fin 128, (20609 + i.val = 6) ∨
      ¬ sexticValue (20609 + i.val) ∣ sexticCover (20609 + i.val) := by
  decide +kernel

private theorem check_20737 :
    ∀ i : Fin 128, (20737 + i.val = 6) ∨
      ¬ sexticValue (20737 + i.val) ∣ sexticCover (20737 + i.val) := by
  decide +kernel

private theorem check_20865 :
    ∀ i : Fin 128, (20865 + i.val = 6) ∨
      ¬ sexticValue (20865 + i.val) ∣ sexticCover (20865 + i.val) := by
  decide +kernel

private theorem check_20993 :
    ∀ i : Fin 128, (20993 + i.val = 6) ∨
      ¬ sexticValue (20993 + i.val) ∣ sexticCover (20993 + i.val) := by
  decide +kernel

private theorem check_21121 :
    ∀ i : Fin 128, (21121 + i.val = 6) ∨
      ¬ sexticValue (21121 + i.val) ∣ sexticCover (21121 + i.val) := by
  decide +kernel

private theorem check_21249 :
    ∀ i : Fin 128, (21249 + i.val = 6) ∨
      ¬ sexticValue (21249 + i.val) ∣ sexticCover (21249 + i.val) := by
  decide +kernel

private theorem check_21377 :
    ∀ i : Fin 128, (21377 + i.val = 6) ∨
      ¬ sexticValue (21377 + i.val) ∣ sexticCover (21377 + i.val) := by
  decide +kernel

private theorem check_21505 :
    ∀ i : Fin 128, (21505 + i.val = 6) ∨
      ¬ sexticValue (21505 + i.val) ∣ sexticCover (21505 + i.val) := by
  decide +kernel

private theorem check_21633 :
    ∀ i : Fin 128, (21633 + i.val = 6) ∨
      ¬ sexticValue (21633 + i.val) ∣ sexticCover (21633 + i.val) := by
  decide +kernel

private theorem check_21761 :
    ∀ i : Fin 128, (21761 + i.val = 6) ∨
      ¬ sexticValue (21761 + i.val) ∣ sexticCover (21761 + i.val) := by
  decide +kernel

private theorem check_21889 :
    ∀ i : Fin 128, (21889 + i.val = 6) ∨
      ¬ sexticValue (21889 + i.val) ∣ sexticCover (21889 + i.val) := by
  decide +kernel

private theorem check_22017 :
    ∀ i : Fin 128, (22017 + i.val = 6) ∨
      ¬ sexticValue (22017 + i.val) ∣ sexticCover (22017 + i.val) := by
  decide +kernel

private theorem check_22145 :
    ∀ i : Fin 128, (22145 + i.val = 6) ∨
      ¬ sexticValue (22145 + i.val) ∣ sexticCover (22145 + i.val) := by
  decide +kernel

private theorem check_22273 :
    ∀ i : Fin 128, (22273 + i.val = 6) ∨
      ¬ sexticValue (22273 + i.val) ∣ sexticCover (22273 + i.val) := by
  decide +kernel

private theorem check_22401 :
    ∀ i : Fin 128, (22401 + i.val = 6) ∨
      ¬ sexticValue (22401 + i.val) ∣ sexticCover (22401 + i.val) := by
  decide +kernel

private theorem check_22529 :
    ∀ i : Fin 128, (22529 + i.val = 6) ∨
      ¬ sexticValue (22529 + i.val) ∣ sexticCover (22529 + i.val) := by
  decide +kernel

private theorem check_22657 :
    ∀ i : Fin 128, (22657 + i.val = 6) ∨
      ¬ sexticValue (22657 + i.val) ∣ sexticCover (22657 + i.val) := by
  decide +kernel

private theorem check_22785 :
    ∀ i : Fin 128, (22785 + i.val = 6) ∨
      ¬ sexticValue (22785 + i.val) ∣ sexticCover (22785 + i.val) := by
  decide +kernel

private theorem check_22913 :
    ∀ i : Fin 128, (22913 + i.val = 6) ∨
      ¬ sexticValue (22913 + i.val) ∣ sexticCover (22913 + i.val) := by
  decide +kernel

private theorem check_23041 :
    ∀ i : Fin 128, (23041 + i.val = 6) ∨
      ¬ sexticValue (23041 + i.val) ∣ sexticCover (23041 + i.val) := by
  decide +kernel

private theorem check_23169 :
    ∀ i : Fin 128, (23169 + i.val = 6) ∨
      ¬ sexticValue (23169 + i.val) ∣ sexticCover (23169 + i.val) := by
  decide +kernel

private theorem check_23297 :
    ∀ i : Fin 128, (23297 + i.val = 6) ∨
      ¬ sexticValue (23297 + i.val) ∣ sexticCover (23297 + i.val) := by
  decide +kernel

private theorem check_23425 :
    ∀ i : Fin 128, (23425 + i.val = 6) ∨
      ¬ sexticValue (23425 + i.val) ∣ sexticCover (23425 + i.val) := by
  decide +kernel

private theorem check_23553 :
    ∀ i : Fin 128, (23553 + i.val = 6) ∨
      ¬ sexticValue (23553 + i.val) ∣ sexticCover (23553 + i.val) := by
  decide +kernel

private theorem check_23681 :
    ∀ i : Fin 128, (23681 + i.val = 6) ∨
      ¬ sexticValue (23681 + i.val) ∣ sexticCover (23681 + i.val) := by
  decide +kernel

private theorem check_23809 :
    ∀ i : Fin 128, (23809 + i.val = 6) ∨
      ¬ sexticValue (23809 + i.val) ∣ sexticCover (23809 + i.val) := by
  decide +kernel

private theorem check_23937 :
    ∀ i : Fin 128, (23937 + i.val = 6) ∨
      ¬ sexticValue (23937 + i.val) ∣ sexticCover (23937 + i.val) := by
  decide +kernel

private theorem check_24065 :
    ∀ i : Fin 128, (24065 + i.val = 6) ∨
      ¬ sexticValue (24065 + i.val) ∣ sexticCover (24065 + i.val) := by
  decide +kernel

private theorem check_24193 :
    ∀ i : Fin 128, (24193 + i.val = 6) ∨
      ¬ sexticValue (24193 + i.val) ∣ sexticCover (24193 + i.val) := by
  decide +kernel

private theorem check_24321 :
    ∀ i : Fin 128, (24321 + i.val = 6) ∨
      ¬ sexticValue (24321 + i.val) ∣ sexticCover (24321 + i.val) := by
  decide +kernel

private theorem check_24449 :
    ∀ i : Fin 128, (24449 + i.val = 6) ∨
      ¬ sexticValue (24449 + i.val) ∣ sexticCover (24449 + i.val) := by
  decide +kernel

private theorem check_24577 :
    ∀ i : Fin 128, (24577 + i.val = 6) ∨
      ¬ sexticValue (24577 + i.val) ∣ sexticCover (24577 + i.val) := by
  decide +kernel

private theorem check_24705 :
    ∀ i : Fin 128, (24705 + i.val = 6) ∨
      ¬ sexticValue (24705 + i.val) ∣ sexticCover (24705 + i.val) := by
  decide +kernel

private theorem check_24833 :
    ∀ i : Fin 128, (24833 + i.val = 6) ∨
      ¬ sexticValue (24833 + i.val) ∣ sexticCover (24833 + i.val) := by
  decide +kernel

private theorem check_24961 :
    ∀ i : Fin 128, (24961 + i.val = 6) ∨
      ¬ sexticValue (24961 + i.val) ∣ sexticCover (24961 + i.val) := by
  decide +kernel

private theorem check_25089 :
    ∀ i : Fin 128, (25089 + i.val = 6) ∨
      ¬ sexticValue (25089 + i.val) ∣ sexticCover (25089 + i.val) := by
  decide +kernel

private theorem check_25217 :
    ∀ i : Fin 128, (25217 + i.val = 6) ∨
      ¬ sexticValue (25217 + i.val) ∣ sexticCover (25217 + i.val) := by
  decide +kernel

private theorem check_25345 :
    ∀ i : Fin 128, (25345 + i.val = 6) ∨
      ¬ sexticValue (25345 + i.val) ∣ sexticCover (25345 + i.val) := by
  decide +kernel

private theorem check_25473 :
    ∀ i : Fin 128, (25473 + i.val = 6) ∨
      ¬ sexticValue (25473 + i.val) ∣ sexticCover (25473 + i.val) := by
  decide +kernel

private theorem check_25601 :
    ∀ i : Fin 128, (25601 + i.val = 6) ∨
      ¬ sexticValue (25601 + i.val) ∣ sexticCover (25601 + i.val) := by
  decide +kernel

private theorem check_25729 :
    ∀ i : Fin 128, (25729 + i.val = 6) ∨
      ¬ sexticValue (25729 + i.val) ∣ sexticCover (25729 + i.val) := by
  decide +kernel

private theorem check_25857 :
    ∀ i : Fin 128, (25857 + i.val = 6) ∨
      ¬ sexticValue (25857 + i.val) ∣ sexticCover (25857 + i.val) := by
  decide +kernel

private theorem check_25985 :
    ∀ i : Fin 128, (25985 + i.val = 6) ∨
      ¬ sexticValue (25985 + i.val) ∣ sexticCover (25985 + i.val) := by
  decide +kernel

private theorem check_26113 :
    ∀ i : Fin 128, (26113 + i.val = 6) ∨
      ¬ sexticValue (26113 + i.val) ∣ sexticCover (26113 + i.val) := by
  decide +kernel

private theorem check_26241 :
    ∀ i : Fin 128, (26241 + i.val = 6) ∨
      ¬ sexticValue (26241 + i.val) ∣ sexticCover (26241 + i.val) := by
  decide +kernel

private theorem check_26369 :
    ∀ i : Fin 128, (26369 + i.val = 6) ∨
      ¬ sexticValue (26369 + i.val) ∣ sexticCover (26369 + i.val) := by
  decide +kernel

private theorem check_26497 :
    ∀ i : Fin 128, (26497 + i.val = 6) ∨
      ¬ sexticValue (26497 + i.val) ∣ sexticCover (26497 + i.val) := by
  decide +kernel

private theorem check_26625 :
    ∀ i : Fin 128, (26625 + i.val = 6) ∨
      ¬ sexticValue (26625 + i.val) ∣ sexticCover (26625 + i.val) := by
  decide +kernel

private theorem check_26753 :
    ∀ i : Fin 128, (26753 + i.val = 6) ∨
      ¬ sexticValue (26753 + i.val) ∣ sexticCover (26753 + i.val) := by
  decide +kernel

private theorem check_26881 :
    ∀ i : Fin 128, (26881 + i.val = 6) ∨
      ¬ sexticValue (26881 + i.val) ∣ sexticCover (26881 + i.val) := by
  decide +kernel

private theorem check_27009 :
    ∀ i : Fin 128, (27009 + i.val = 6) ∨
      ¬ sexticValue (27009 + i.val) ∣ sexticCover (27009 + i.val) := by
  decide +kernel

private theorem check_27137 :
    ∀ i : Fin 128, (27137 + i.val = 6) ∨
      ¬ sexticValue (27137 + i.val) ∣ sexticCover (27137 + i.val) := by
  decide +kernel

private theorem check_27265 :
    ∀ i : Fin 128, (27265 + i.val = 6) ∨
      ¬ sexticValue (27265 + i.val) ∣ sexticCover (27265 + i.val) := by
  decide +kernel

private theorem check_27393 :
    ∀ i : Fin 128, (27393 + i.val = 6) ∨
      ¬ sexticValue (27393 + i.val) ∣ sexticCover (27393 + i.val) := by
  decide +kernel

private theorem check_27521 :
    ∀ i : Fin 128, (27521 + i.val = 6) ∨
      ¬ sexticValue (27521 + i.val) ∣ sexticCover (27521 + i.val) := by
  decide +kernel

private theorem check_27649 :
    ∀ i : Fin 128, (27649 + i.val = 6) ∨
      ¬ sexticValue (27649 + i.val) ∣ sexticCover (27649 + i.val) := by
  decide +kernel

private theorem check_27777 :
    ∀ i : Fin 128, (27777 + i.val = 6) ∨
      ¬ sexticValue (27777 + i.val) ∣ sexticCover (27777 + i.val) := by
  decide +kernel

private theorem check_27905 :
    ∀ i : Fin 128, (27905 + i.val = 6) ∨
      ¬ sexticValue (27905 + i.val) ∣ sexticCover (27905 + i.val) := by
  decide +kernel

private theorem check_28033 :
    ∀ i : Fin 128, (28033 + i.val = 6) ∨
      ¬ sexticValue (28033 + i.val) ∣ sexticCover (28033 + i.val) := by
  decide +kernel

private theorem check_28161 :
    ∀ i : Fin 128, (28161 + i.val = 6) ∨
      ¬ sexticValue (28161 + i.val) ∣ sexticCover (28161 + i.val) := by
  decide +kernel

private theorem check_28289 :
    ∀ i : Fin 128, (28289 + i.val = 6) ∨
      ¬ sexticValue (28289 + i.val) ∣ sexticCover (28289 + i.val) := by
  decide +kernel

private theorem check_28417 :
    ∀ i : Fin 128, (28417 + i.val = 6) ∨
      ¬ sexticValue (28417 + i.val) ∣ sexticCover (28417 + i.val) := by
  decide +kernel

private theorem check_28545 :
    ∀ i : Fin 128, (28545 + i.val = 6) ∨
      ¬ sexticValue (28545 + i.val) ∣ sexticCover (28545 + i.val) := by
  decide +kernel

private theorem check_28673 :
    ∀ i : Fin 128, (28673 + i.val = 6) ∨
      ¬ sexticValue (28673 + i.val) ∣ sexticCover (28673 + i.val) := by
  decide +kernel

private theorem check_28801 :
    ∀ i : Fin 128, (28801 + i.val = 6) ∨
      ¬ sexticValue (28801 + i.val) ∣ sexticCover (28801 + i.val) := by
  decide +kernel

private theorem check_28929 :
    ∀ i : Fin 128, (28929 + i.val = 6) ∨
      ¬ sexticValue (28929 + i.val) ∣ sexticCover (28929 + i.val) := by
  decide +kernel

private theorem check_29057 :
    ∀ i : Fin 128, (29057 + i.val = 6) ∨
      ¬ sexticValue (29057 + i.val) ∣ sexticCover (29057 + i.val) := by
  decide +kernel

private theorem check_29185 :
    ∀ i : Fin 128, (29185 + i.val = 6) ∨
      ¬ sexticValue (29185 + i.val) ∣ sexticCover (29185 + i.val) := by
  decide +kernel

private theorem check_29313 :
    ∀ i : Fin 128, (29313 + i.val = 6) ∨
      ¬ sexticValue (29313 + i.val) ∣ sexticCover (29313 + i.val) := by
  decide +kernel

private theorem check_29441 :
    ∀ i : Fin 128, (29441 + i.val = 6) ∨
      ¬ sexticValue (29441 + i.val) ∣ sexticCover (29441 + i.val) := by
  decide +kernel

private theorem check_29569 :
    ∀ i : Fin 128, (29569 + i.val = 6) ∨
      ¬ sexticValue (29569 + i.val) ∣ sexticCover (29569 + i.val) := by
  decide +kernel

private theorem check_29697 :
    ∀ i : Fin 128, (29697 + i.val = 6) ∨
      ¬ sexticValue (29697 + i.val) ∣ sexticCover (29697 + i.val) := by
  decide +kernel

private theorem check_29825 :
    ∀ i : Fin 128, (29825 + i.val = 6) ∨
      ¬ sexticValue (29825 + i.val) ∣ sexticCover (29825 + i.val) := by
  decide +kernel

private theorem check_29953 :
    ∀ i : Fin 128, (29953 + i.val = 6) ∨
      ¬ sexticValue (29953 + i.val) ∣ sexticCover (29953 + i.val) := by
  decide +kernel

private theorem check_30081 :
    ∀ i : Fin 128, (30081 + i.val = 6) ∨
      ¬ sexticValue (30081 + i.val) ∣ sexticCover (30081 + i.val) := by
  decide +kernel

private theorem check_30209 :
    ∀ i : Fin 128, (30209 + i.val = 6) ∨
      ¬ sexticValue (30209 + i.val) ∣ sexticCover (30209 + i.val) := by
  decide +kernel

private theorem check_30337 :
    ∀ i : Fin 128, (30337 + i.val = 6) ∨
      ¬ sexticValue (30337 + i.val) ∣ sexticCover (30337 + i.val) := by
  decide +kernel

private theorem check_30465 :
    ∀ i : Fin 128, (30465 + i.val = 6) ∨
      ¬ sexticValue (30465 + i.val) ∣ sexticCover (30465 + i.val) := by
  decide +kernel

private theorem check_30593 :
    ∀ i : Fin 128, (30593 + i.val = 6) ∨
      ¬ sexticValue (30593 + i.val) ∣ sexticCover (30593 + i.val) := by
  decide +kernel

private theorem check_30721 :
    ∀ i : Fin 128, (30721 + i.val = 6) ∨
      ¬ sexticValue (30721 + i.val) ∣ sexticCover (30721 + i.val) := by
  decide +kernel

private theorem check_30849 :
    ∀ i : Fin 128, (30849 + i.val = 6) ∨
      ¬ sexticValue (30849 + i.val) ∣ sexticCover (30849 + i.val) := by
  decide +kernel

private theorem check_30977 :
    ∀ i : Fin 128, (30977 + i.val = 6) ∨
      ¬ sexticValue (30977 + i.val) ∣ sexticCover (30977 + i.val) := by
  decide +kernel

private theorem check_31105 :
    ∀ i : Fin 128, (31105 + i.val = 6) ∨
      ¬ sexticValue (31105 + i.val) ∣ sexticCover (31105 + i.val) := by
  decide +kernel

private theorem check_31233 :
    ∀ i : Fin 128, (31233 + i.val = 6) ∨
      ¬ sexticValue (31233 + i.val) ∣ sexticCover (31233 + i.val) := by
  decide +kernel

private theorem check_31361 :
    ∀ i : Fin 128, (31361 + i.val = 6) ∨
      ¬ sexticValue (31361 + i.val) ∣ sexticCover (31361 + i.val) := by
  decide +kernel

private theorem check_31489 :
    ∀ i : Fin 128, (31489 + i.val = 6) ∨
      ¬ sexticValue (31489 + i.val) ∣ sexticCover (31489 + i.val) := by
  decide +kernel

private theorem check_31617 :
    ∀ i : Fin 128, (31617 + i.val = 6) ∨
      ¬ sexticValue (31617 + i.val) ∣ sexticCover (31617 + i.val) := by
  decide +kernel

private theorem check_31745 :
    ∀ i : Fin 128, (31745 + i.val = 6) ∨
      ¬ sexticValue (31745 + i.val) ∣ sexticCover (31745 + i.val) := by
  decide +kernel

private theorem check_31873 :
    ∀ i : Fin 128, (31873 + i.val = 6) ∨
      ¬ sexticValue (31873 + i.val) ∣ sexticCover (31873 + i.val) := by
  decide +kernel

private theorem check_32001 :
    ∀ i : Fin 128, (32001 + i.val = 6) ∨
      ¬ sexticValue (32001 + i.val) ∣ sexticCover (32001 + i.val) := by
  decide +kernel

private theorem check_32129 :
    ∀ i : Fin 128, (32129 + i.val = 6) ∨
      ¬ sexticValue (32129 + i.val) ∣ sexticCover (32129 + i.val) := by
  decide +kernel

private theorem check_32257 :
    ∀ i : Fin 128, (32257 + i.val = 6) ∨
      ¬ sexticValue (32257 + i.val) ∣ sexticCover (32257 + i.val) := by
  decide +kernel

private theorem check_32385 :
    ∀ i : Fin 128, (32385 + i.val = 6) ∨
      ¬ sexticValue (32385 + i.val) ∣ sexticCover (32385 + i.val) := by
  decide +kernel

private theorem check_32513 :
    ∀ i : Fin 128, (32513 + i.val = 6) ∨
      ¬ sexticValue (32513 + i.val) ∣ sexticCover (32513 + i.val) := by
  decide +kernel

private theorem check_32641 :
    ∀ i : Fin 128, (32641 + i.val = 6) ∨
      ¬ sexticValue (32641 + i.val) ∣ sexticCover (32641 + i.val) := by
  decide +kernel

private theorem check_32769 :
    ∀ i : Fin 128, (32769 + i.val = 6) ∨
      ¬ sexticValue (32769 + i.val) ∣ sexticCover (32769 + i.val) := by
  decide +kernel

private theorem check_32897 :
    ∀ i : Fin 128, (32897 + i.val = 6) ∨
      ¬ sexticValue (32897 + i.val) ∣ sexticCover (32897 + i.val) := by
  decide +kernel

private theorem check_33025 :
    ∀ i : Fin 128, (33025 + i.val = 6) ∨
      ¬ sexticValue (33025 + i.val) ∣ sexticCover (33025 + i.val) := by
  decide +kernel

private theorem check_33153 :
    ∀ i : Fin 128, (33153 + i.val = 6) ∨
      ¬ sexticValue (33153 + i.val) ∣ sexticCover (33153 + i.val) := by
  decide +kernel

private theorem check_33281 :
    ∀ i : Fin 128, (33281 + i.val = 6) ∨
      ¬ sexticValue (33281 + i.val) ∣ sexticCover (33281 + i.val) := by
  decide +kernel

private theorem check_33409 :
    ∀ i : Fin 128, (33409 + i.val = 6) ∨
      ¬ sexticValue (33409 + i.val) ∣ sexticCover (33409 + i.val) := by
  decide +kernel

private theorem check_33537 :
    ∀ i : Fin 128, (33537 + i.val = 6) ∨
      ¬ sexticValue (33537 + i.val) ∣ sexticCover (33537 + i.val) := by
  decide +kernel

private theorem check_33665 :
    ∀ i : Fin 128, (33665 + i.val = 6) ∨
      ¬ sexticValue (33665 + i.val) ∣ sexticCover (33665 + i.val) := by
  decide +kernel

private theorem check_33793 :
    ∀ i : Fin 128, (33793 + i.val = 6) ∨
      ¬ sexticValue (33793 + i.val) ∣ sexticCover (33793 + i.val) := by
  decide +kernel

private theorem check_33921 :
    ∀ i : Fin 128, (33921 + i.val = 6) ∨
      ¬ sexticValue (33921 + i.val) ∣ sexticCover (33921 + i.val) := by
  decide +kernel

private theorem check_34049 :
    ∀ i : Fin 128, (34049 + i.val = 6) ∨
      ¬ sexticValue (34049 + i.val) ∣ sexticCover (34049 + i.val) := by
  decide +kernel

private theorem check_34177 :
    ∀ i : Fin 128, (34177 + i.val = 6) ∨
      ¬ sexticValue (34177 + i.val) ∣ sexticCover (34177 + i.val) := by
  decide +kernel

private theorem check_34305 :
    ∀ i : Fin 128, (34305 + i.val = 6) ∨
      ¬ sexticValue (34305 + i.val) ∣ sexticCover (34305 + i.val) := by
  decide +kernel

private theorem check_34433 :
    ∀ i : Fin 128, (34433 + i.val = 6) ∨
      ¬ sexticValue (34433 + i.val) ∣ sexticCover (34433 + i.val) := by
  decide +kernel

private theorem check_34561 :
    ∀ i : Fin 128, (34561 + i.val = 6) ∨
      ¬ sexticValue (34561 + i.val) ∣ sexticCover (34561 + i.val) := by
  decide +kernel

private theorem check_34689 :
    ∀ i : Fin 128, (34689 + i.val = 6) ∨
      ¬ sexticValue (34689 + i.val) ∣ sexticCover (34689 + i.val) := by
  decide +kernel

private theorem check_34817 :
    ∀ i : Fin 128, (34817 + i.val = 6) ∨
      ¬ sexticValue (34817 + i.val) ∣ sexticCover (34817 + i.val) := by
  decide +kernel

private theorem check_34945 :
    ∀ i : Fin 128, (34945 + i.val = 6) ∨
      ¬ sexticValue (34945 + i.val) ∣ sexticCover (34945 + i.val) := by
  decide +kernel

private theorem check_35073 :
    ∀ i : Fin 128, (35073 + i.val = 6) ∨
      ¬ sexticValue (35073 + i.val) ∣ sexticCover (35073 + i.val) := by
  decide +kernel

private theorem check_35201 :
    ∀ i : Fin 128, (35201 + i.val = 6) ∨
      ¬ sexticValue (35201 + i.val) ∣ sexticCover (35201 + i.val) := by
  decide +kernel

private theorem check_35329 :
    ∀ i : Fin 128, (35329 + i.val = 6) ∨
      ¬ sexticValue (35329 + i.val) ∣ sexticCover (35329 + i.val) := by
  decide +kernel

private theorem check_35457 :
    ∀ i : Fin 128, (35457 + i.val = 6) ∨
      ¬ sexticValue (35457 + i.val) ∣ sexticCover (35457 + i.val) := by
  decide +kernel

private theorem check_35585 :
    ∀ i : Fin 128, (35585 + i.val = 6) ∨
      ¬ sexticValue (35585 + i.val) ∣ sexticCover (35585 + i.val) := by
  decide +kernel

private theorem check_35713 :
    ∀ i : Fin 128, (35713 + i.val = 6) ∨
      ¬ sexticValue (35713 + i.val) ∣ sexticCover (35713 + i.val) := by
  decide +kernel

private theorem check_35841 :
    ∀ i : Fin 128, (35841 + i.val = 6) ∨
      ¬ sexticValue (35841 + i.val) ∣ sexticCover (35841 + i.val) := by
  decide +kernel

private theorem check_35969 :
    ∀ i : Fin 128, (35969 + i.val = 6) ∨
      ¬ sexticValue (35969 + i.val) ∣ sexticCover (35969 + i.val) := by
  decide +kernel

private theorem check_36097 :
    ∀ i : Fin 128, (36097 + i.val = 6) ∨
      ¬ sexticValue (36097 + i.val) ∣ sexticCover (36097 + i.val) := by
  decide +kernel

private theorem check_36225 :
    ∀ i : Fin 128, (36225 + i.val = 6) ∨
      ¬ sexticValue (36225 + i.val) ∣ sexticCover (36225 + i.val) := by
  decide +kernel

private theorem check_36353 :
    ∀ i : Fin 128, (36353 + i.val = 6) ∨
      ¬ sexticValue (36353 + i.val) ∣ sexticCover (36353 + i.val) := by
  decide +kernel

private theorem check_36481 :
    ∀ i : Fin 128, (36481 + i.val = 6) ∨
      ¬ sexticValue (36481 + i.val) ∣ sexticCover (36481 + i.val) := by
  decide +kernel

private theorem check_36609 :
    ∀ i : Fin 128, (36609 + i.val = 6) ∨
      ¬ sexticValue (36609 + i.val) ∣ sexticCover (36609 + i.val) := by
  decide +kernel

private theorem check_36737 :
    ∀ i : Fin 128, (36737 + i.val = 6) ∨
      ¬ sexticValue (36737 + i.val) ∣ sexticCover (36737 + i.val) := by
  decide +kernel

private theorem check_36865 :
    ∀ i : Fin 128, (36865 + i.val = 6) ∨
      ¬ sexticValue (36865 + i.val) ∣ sexticCover (36865 + i.val) := by
  decide +kernel

private theorem check_36993 :
    ∀ i : Fin 128, (36993 + i.val = 6) ∨
      ¬ sexticValue (36993 + i.val) ∣ sexticCover (36993 + i.val) := by
  decide +kernel

private theorem check_37121 :
    ∀ i : Fin 128, (37121 + i.val = 6) ∨
      ¬ sexticValue (37121 + i.val) ∣ sexticCover (37121 + i.val) := by
  decide +kernel

private theorem check_37249 :
    ∀ i : Fin 128, (37249 + i.val = 6) ∨
      ¬ sexticValue (37249 + i.val) ∣ sexticCover (37249 + i.val) := by
  decide +kernel

private theorem check_37377 :
    ∀ i : Fin 128, (37377 + i.val = 6) ∨
      ¬ sexticValue (37377 + i.val) ∣ sexticCover (37377 + i.val) := by
  decide +kernel

private theorem check_37505 :
    ∀ i : Fin 128, (37505 + i.val = 6) ∨
      ¬ sexticValue (37505 + i.val) ∣ sexticCover (37505 + i.val) := by
  decide +kernel

private theorem check_37633 :
    ∀ i : Fin 128, (37633 + i.val = 6) ∨
      ¬ sexticValue (37633 + i.val) ∣ sexticCover (37633 + i.val) := by
  decide +kernel

private theorem check_37761 :
    ∀ i : Fin 128, (37761 + i.val = 6) ∨
      ¬ sexticValue (37761 + i.val) ∣ sexticCover (37761 + i.val) := by
  decide +kernel

private theorem check_37889 :
    ∀ i : Fin 128, (37889 + i.val = 6) ∨
      ¬ sexticValue (37889 + i.val) ∣ sexticCover (37889 + i.val) := by
  decide +kernel

private theorem check_38017 :
    ∀ i : Fin 128, (38017 + i.val = 6) ∨
      ¬ sexticValue (38017 + i.val) ∣ sexticCover (38017 + i.val) := by
  decide +kernel

private theorem check_38145 :
    ∀ i : Fin 128, (38145 + i.val = 6) ∨
      ¬ sexticValue (38145 + i.val) ∣ sexticCover (38145 + i.val) := by
  decide +kernel

private theorem check_38273 :
    ∀ i : Fin 128, (38273 + i.val = 6) ∨
      ¬ sexticValue (38273 + i.val) ∣ sexticCover (38273 + i.val) := by
  decide +kernel

private theorem check_38401 :
    ∀ i : Fin 128, (38401 + i.val = 6) ∨
      ¬ sexticValue (38401 + i.val) ∣ sexticCover (38401 + i.val) := by
  decide +kernel

private theorem check_38529 :
    ∀ i : Fin 128, (38529 + i.val = 6) ∨
      ¬ sexticValue (38529 + i.val) ∣ sexticCover (38529 + i.val) := by
  decide +kernel

private theorem check_38657 :
    ∀ i : Fin 128, (38657 + i.val = 6) ∨
      ¬ sexticValue (38657 + i.val) ∣ sexticCover (38657 + i.val) := by
  decide +kernel

private theorem check_38785 :
    ∀ i : Fin 128, (38785 + i.val = 6) ∨
      ¬ sexticValue (38785 + i.val) ∣ sexticCover (38785 + i.val) := by
  decide +kernel

private theorem check_38913 :
    ∀ i : Fin 128, (38913 + i.val = 6) ∨
      ¬ sexticValue (38913 + i.val) ∣ sexticCover (38913 + i.val) := by
  decide +kernel

private theorem check_39041 :
    ∀ i : Fin 128, (39041 + i.val = 6) ∨
      ¬ sexticValue (39041 + i.val) ∣ sexticCover (39041 + i.val) := by
  decide +kernel

private theorem check_39169 :
    ∀ i : Fin 128, (39169 + i.val = 6) ∨
      ¬ sexticValue (39169 + i.val) ∣ sexticCover (39169 + i.val) := by
  decide +kernel

private theorem check_39297 :
    ∀ i : Fin 128, (39297 + i.val = 6) ∨
      ¬ sexticValue (39297 + i.val) ∣ sexticCover (39297 + i.val) := by
  decide +kernel

private theorem check_39425 :
    ∀ i : Fin 128, (39425 + i.val = 6) ∨
      ¬ sexticValue (39425 + i.val) ∣ sexticCover (39425 + i.val) := by
  decide +kernel

private theorem check_39553 :
    ∀ i : Fin 128, (39553 + i.val = 6) ∨
      ¬ sexticValue (39553 + i.val) ∣ sexticCover (39553 + i.val) := by
  decide +kernel

private theorem check_39681 :
    ∀ i : Fin 128, (39681 + i.val = 6) ∨
      ¬ sexticValue (39681 + i.val) ∣ sexticCover (39681 + i.val) := by
  decide +kernel

private theorem check_39809 :
    ∀ i : Fin 128, (39809 + i.val = 6) ∨
      ¬ sexticValue (39809 + i.val) ∣ sexticCover (39809 + i.val) := by
  decide +kernel

private theorem check_39937 :
    ∀ i : Fin 128, (39937 + i.val = 6) ∨
      ¬ sexticValue (39937 + i.val) ∣ sexticCover (39937 + i.val) := by
  decide +kernel

private theorem check_40065 :
    ∀ i : Fin 128, (40065 + i.val = 6) ∨
      ¬ sexticValue (40065 + i.val) ∣ sexticCover (40065 + i.val) := by
  decide +kernel

private theorem check_40193 :
    ∀ i : Fin 128, (40193 + i.val = 6) ∨
      ¬ sexticValue (40193 + i.val) ∣ sexticCover (40193 + i.val) := by
  decide +kernel

private theorem check_40321 :
    ∀ i : Fin 128, (40321 + i.val = 6) ∨
      ¬ sexticValue (40321 + i.val) ∣ sexticCover (40321 + i.val) := by
  decide +kernel

private theorem check_40449 :
    ∀ i : Fin 128, (40449 + i.val = 6) ∨
      ¬ sexticValue (40449 + i.val) ∣ sexticCover (40449 + i.val) := by
  decide +kernel

private theorem check_40577 :
    ∀ i : Fin 128, (40577 + i.val = 6) ∨
      ¬ sexticValue (40577 + i.val) ∣ sexticCover (40577 + i.val) := by
  decide +kernel

private theorem check_40705 :
    ∀ i : Fin 128, (40705 + i.val = 6) ∨
      ¬ sexticValue (40705 + i.val) ∣ sexticCover (40705 + i.val) := by
  decide +kernel

private theorem check_40833 :
    ∀ i : Fin 128, (40833 + i.val = 6) ∨
      ¬ sexticValue (40833 + i.val) ∣ sexticCover (40833 + i.val) := by
  decide +kernel

private theorem check_40961 :
    ∀ i : Fin 128, (40961 + i.val = 6) ∨
      ¬ sexticValue (40961 + i.val) ∣ sexticCover (40961 + i.val) := by
  decide +kernel

private theorem check_41089 :
    ∀ i : Fin 128, (41089 + i.val = 6) ∨
      ¬ sexticValue (41089 + i.val) ∣ sexticCover (41089 + i.val) := by
  decide +kernel

private theorem check_41217 :
    ∀ i : Fin 128, (41217 + i.val = 6) ∨
      ¬ sexticValue (41217 + i.val) ∣ sexticCover (41217 + i.val) := by
  decide +kernel

private theorem check_41345 :
    ∀ i : Fin 128, (41345 + i.val = 6) ∨
      ¬ sexticValue (41345 + i.val) ∣ sexticCover (41345 + i.val) := by
  decide +kernel

private theorem check_41473 :
    ∀ i : Fin 128, (41473 + i.val = 6) ∨
      ¬ sexticValue (41473 + i.val) ∣ sexticCover (41473 + i.val) := by
  decide +kernel

private theorem check_41601 :
    ∀ i : Fin 128, (41601 + i.val = 6) ∨
      ¬ sexticValue (41601 + i.val) ∣ sexticCover (41601 + i.val) := by
  decide +kernel

private theorem check_41729 :
    ∀ i : Fin 128, (41729 + i.val = 6) ∨
      ¬ sexticValue (41729 + i.val) ∣ sexticCover (41729 + i.val) := by
  decide +kernel

private theorem check_41857 :
    ∀ i : Fin 128, (41857 + i.val = 6) ∨
      ¬ sexticValue (41857 + i.val) ∣ sexticCover (41857 + i.val) := by
  decide +kernel

private theorem check_41985 :
    ∀ i : Fin 128, (41985 + i.val = 6) ∨
      ¬ sexticValue (41985 + i.val) ∣ sexticCover (41985 + i.val) := by
  decide +kernel

private theorem check_42113 :
    ∀ i : Fin 128, (42113 + i.val = 6) ∨
      ¬ sexticValue (42113 + i.val) ∣ sexticCover (42113 + i.val) := by
  decide +kernel

private theorem check_42241 :
    ∀ i : Fin 128, (42241 + i.val = 6) ∨
      ¬ sexticValue (42241 + i.val) ∣ sexticCover (42241 + i.val) := by
  decide +kernel

private theorem check_42369 :
    ∀ i : Fin 128, (42369 + i.val = 6) ∨
      ¬ sexticValue (42369 + i.val) ∣ sexticCover (42369 + i.val) := by
  decide +kernel

private theorem check_42497 :
    ∀ i : Fin 128, (42497 + i.val = 6) ∨
      ¬ sexticValue (42497 + i.val) ∣ sexticCover (42497 + i.val) := by
  decide +kernel

private theorem check_42625 :
    ∀ i : Fin 128, (42625 + i.val = 6) ∨
      ¬ sexticValue (42625 + i.val) ∣ sexticCover (42625 + i.val) := by
  decide +kernel

private theorem check_42753 :
    ∀ i : Fin 128, (42753 + i.val = 6) ∨
      ¬ sexticValue (42753 + i.val) ∣ sexticCover (42753 + i.val) := by
  decide +kernel

private theorem check_42881 :
    ∀ i : Fin 128, (42881 + i.val = 6) ∨
      ¬ sexticValue (42881 + i.val) ∣ sexticCover (42881 + i.val) := by
  decide +kernel

private theorem check_43009 :
    ∀ i : Fin 128, (43009 + i.val = 6) ∨
      ¬ sexticValue (43009 + i.val) ∣ sexticCover (43009 + i.val) := by
  decide +kernel

private theorem check_43137 :
    ∀ i : Fin 128, (43137 + i.val = 6) ∨
      ¬ sexticValue (43137 + i.val) ∣ sexticCover (43137 + i.val) := by
  decide +kernel

private theorem check_43265 :
    ∀ i : Fin 128, (43265 + i.val = 6) ∨
      ¬ sexticValue (43265 + i.val) ∣ sexticCover (43265 + i.val) := by
  decide +kernel

private theorem check_43393 :
    ∀ i : Fin 128, (43393 + i.val = 6) ∨
      ¬ sexticValue (43393 + i.val) ∣ sexticCover (43393 + i.val) := by
  decide +kernel

private theorem check_43521 :
    ∀ i : Fin 128, (43521 + i.val = 6) ∨
      ¬ sexticValue (43521 + i.val) ∣ sexticCover (43521 + i.val) := by
  decide +kernel

private theorem check_43649 :
    ∀ i : Fin 128, (43649 + i.val = 6) ∨
      ¬ sexticValue (43649 + i.val) ∣ sexticCover (43649 + i.val) := by
  decide +kernel

private theorem check_43777 :
    ∀ i : Fin 128, (43777 + i.val = 6) ∨
      ¬ sexticValue (43777 + i.val) ∣ sexticCover (43777 + i.val) := by
  decide +kernel

private theorem check_43905 :
    ∀ i : Fin 128, (43905 + i.val = 6) ∨
      ¬ sexticValue (43905 + i.val) ∣ sexticCover (43905 + i.val) := by
  decide +kernel

private theorem check_44033 :
    ∀ i : Fin 128, (44033 + i.val = 6) ∨
      ¬ sexticValue (44033 + i.val) ∣ sexticCover (44033 + i.val) := by
  decide +kernel

private theorem check_44161 :
    ∀ i : Fin 128, (44161 + i.val = 6) ∨
      ¬ sexticValue (44161 + i.val) ∣ sexticCover (44161 + i.val) := by
  decide +kernel

private theorem check_44289 :
    ∀ i : Fin 128, (44289 + i.val = 6) ∨
      ¬ sexticValue (44289 + i.val) ∣ sexticCover (44289 + i.val) := by
  decide +kernel

private theorem check_44417 :
    ∀ i : Fin 128, (44417 + i.val = 6) ∨
      ¬ sexticValue (44417 + i.val) ∣ sexticCover (44417 + i.val) := by
  decide +kernel

private theorem check_44545 :
    ∀ i : Fin 128, (44545 + i.val = 6) ∨
      ¬ sexticValue (44545 + i.val) ∣ sexticCover (44545 + i.val) := by
  decide +kernel

private theorem check_44673 :
    ∀ i : Fin 128, (44673 + i.val = 6) ∨
      ¬ sexticValue (44673 + i.val) ∣ sexticCover (44673 + i.val) := by
  decide +kernel

private theorem check_44801 :
    ∀ i : Fin 128, (44801 + i.val = 6) ∨
      ¬ sexticValue (44801 + i.val) ∣ sexticCover (44801 + i.val) := by
  decide +kernel

private theorem check_44929 :
    ∀ i : Fin 71, (44929 + i.val = 6) ∨
      ¬ sexticValue (44929 + i.val) ∣ sexticCover (44929 + i.val) := by
  decide +kernel

/-- Within the analytic exponent bound, only six passes the exact divisibility screen. -/
theorem sextic_exponent_of_cover {n : ℕ} (hn : 1 ≤ n) (hn' : n < 45000)
    (hc : sexticValue n ∣ sexticCover n) : n = 6 := by
  by_cases h : n < 22529
  · by_cases h : n < 11265
    · by_cases h : n < 5633
      · by_cases h : n < 2817
        · by_cases h : n < 1409
          · by_cases h : n < 641
            · by_cases h : n < 257
              · by_cases h : n < 129
                · have h := check_1 ⟨n - 1, by omega⟩
                  have heq : 1 + (n - 1) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · have h := check_129 ⟨n - 129, by omega⟩
                  have heq : 129 + (n - 129) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 385
                · have h := check_257 ⟨n - 257, by omega⟩
                  have heq : 257 + (n - 257) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 513
                  · have h := check_385 ⟨n - 385, by omega⟩
                    have heq : 385 + (n - 385) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_513 ⟨n - 513, by omega⟩
                    have heq : 513 + (n - 513) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
            · by_cases h : n < 1025
              · by_cases h : n < 769
                · have h := check_641 ⟨n - 641, by omega⟩
                  have heq : 641 + (n - 641) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 897
                  · have h := check_769 ⟨n - 769, by omega⟩
                    have heq : 769 + (n - 769) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_897 ⟨n - 897, by omega⟩
                    have heq : 897 + (n - 897) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 1153
                · have h := check_1025 ⟨n - 1025, by omega⟩
                  have heq : 1025 + (n - 1025) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 1281
                  · have h := check_1153 ⟨n - 1153, by omega⟩
                    have heq : 1153 + (n - 1153) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_1281 ⟨n - 1281, by omega⟩
                    have heq : 1281 + (n - 1281) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
          · by_cases h : n < 2049
            · by_cases h : n < 1665
              · by_cases h : n < 1537
                · have h := check_1409 ⟨n - 1409, by omega⟩
                  have heq : 1409 + (n - 1409) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · have h := check_1537 ⟨n - 1537, by omega⟩
                  have heq : 1537 + (n - 1537) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 1793
                · have h := check_1665 ⟨n - 1665, by omega⟩
                  have heq : 1665 + (n - 1665) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 1921
                  · have h := check_1793 ⟨n - 1793, by omega⟩
                    have heq : 1793 + (n - 1793) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_1921 ⟨n - 1921, by omega⟩
                    have heq : 1921 + (n - 1921) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
            · by_cases h : n < 2433
              · by_cases h : n < 2177
                · have h := check_2049 ⟨n - 2049, by omega⟩
                  have heq : 2049 + (n - 2049) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 2305
                  · have h := check_2177 ⟨n - 2177, by omega⟩
                    have heq : 2177 + (n - 2177) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_2305 ⟨n - 2305, by omega⟩
                    have heq : 2305 + (n - 2305) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 2561
                · have h := check_2433 ⟨n - 2433, by omega⟩
                  have heq : 2433 + (n - 2433) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 2689
                  · have h := check_2561 ⟨n - 2561, by omega⟩
                    have heq : 2561 + (n - 2561) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_2689 ⟨n - 2689, by omega⟩
                    have heq : 2689 + (n - 2689) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
        · by_cases h : n < 4225
          · by_cases h : n < 3457
            · by_cases h : n < 3073
              · by_cases h : n < 2945
                · have h := check_2817 ⟨n - 2817, by omega⟩
                  have heq : 2817 + (n - 2817) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · have h := check_2945 ⟨n - 2945, by omega⟩
                  have heq : 2945 + (n - 2945) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 3201
                · have h := check_3073 ⟨n - 3073, by omega⟩
                  have heq : 3073 + (n - 3073) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 3329
                  · have h := check_3201 ⟨n - 3201, by omega⟩
                    have heq : 3201 + (n - 3201) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_3329 ⟨n - 3329, by omega⟩
                    have heq : 3329 + (n - 3329) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
            · by_cases h : n < 3841
              · by_cases h : n < 3585
                · have h := check_3457 ⟨n - 3457, by omega⟩
                  have heq : 3457 + (n - 3457) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 3713
                  · have h := check_3585 ⟨n - 3585, by omega⟩
                    have heq : 3585 + (n - 3585) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_3713 ⟨n - 3713, by omega⟩
                    have heq : 3713 + (n - 3713) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 3969
                · have h := check_3841 ⟨n - 3841, by omega⟩
                  have heq : 3841 + (n - 3841) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 4097
                  · have h := check_3969 ⟨n - 3969, by omega⟩
                    have heq : 3969 + (n - 3969) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_4097 ⟨n - 4097, by omega⟩
                    have heq : 4097 + (n - 4097) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
          · by_cases h : n < 4865
            · by_cases h : n < 4481
              · by_cases h : n < 4353
                · have h := check_4225 ⟨n - 4225, by omega⟩
                  have heq : 4225 + (n - 4225) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · have h := check_4353 ⟨n - 4353, by omega⟩
                  have heq : 4353 + (n - 4353) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 4609
                · have h := check_4481 ⟨n - 4481, by omega⟩
                  have heq : 4481 + (n - 4481) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 4737
                  · have h := check_4609 ⟨n - 4609, by omega⟩
                    have heq : 4609 + (n - 4609) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_4737 ⟨n - 4737, by omega⟩
                    have heq : 4737 + (n - 4737) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
            · by_cases h : n < 5249
              · by_cases h : n < 4993
                · have h := check_4865 ⟨n - 4865, by omega⟩
                  have heq : 4865 + (n - 4865) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 5121
                  · have h := check_4993 ⟨n - 4993, by omega⟩
                    have heq : 4993 + (n - 4993) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_5121 ⟨n - 5121, by omega⟩
                    have heq : 5121 + (n - 5121) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 5377
                · have h := check_5249 ⟨n - 5249, by omega⟩
                  have heq : 5249 + (n - 5249) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 5505
                  · have h := check_5377 ⟨n - 5377, by omega⟩
                    have heq : 5377 + (n - 5377) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_5505 ⟨n - 5505, by omega⟩
                    have heq : 5505 + (n - 5505) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
      · by_cases h : n < 8449
        · by_cases h : n < 7041
          · by_cases h : n < 6273
            · by_cases h : n < 5889
              · by_cases h : n < 5761
                · have h := check_5633 ⟨n - 5633, by omega⟩
                  have heq : 5633 + (n - 5633) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · have h := check_5761 ⟨n - 5761, by omega⟩
                  have heq : 5761 + (n - 5761) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 6017
                · have h := check_5889 ⟨n - 5889, by omega⟩
                  have heq : 5889 + (n - 5889) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 6145
                  · have h := check_6017 ⟨n - 6017, by omega⟩
                    have heq : 6017 + (n - 6017) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_6145 ⟨n - 6145, by omega⟩
                    have heq : 6145 + (n - 6145) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
            · by_cases h : n < 6657
              · by_cases h : n < 6401
                · have h := check_6273 ⟨n - 6273, by omega⟩
                  have heq : 6273 + (n - 6273) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 6529
                  · have h := check_6401 ⟨n - 6401, by omega⟩
                    have heq : 6401 + (n - 6401) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_6529 ⟨n - 6529, by omega⟩
                    have heq : 6529 + (n - 6529) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 6785
                · have h := check_6657 ⟨n - 6657, by omega⟩
                  have heq : 6657 + (n - 6657) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 6913
                  · have h := check_6785 ⟨n - 6785, by omega⟩
                    have heq : 6785 + (n - 6785) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_6913 ⟨n - 6913, by omega⟩
                    have heq : 6913 + (n - 6913) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
          · by_cases h : n < 7681
            · by_cases h : n < 7297
              · by_cases h : n < 7169
                · have h := check_7041 ⟨n - 7041, by omega⟩
                  have heq : 7041 + (n - 7041) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · have h := check_7169 ⟨n - 7169, by omega⟩
                  have heq : 7169 + (n - 7169) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 7425
                · have h := check_7297 ⟨n - 7297, by omega⟩
                  have heq : 7297 + (n - 7297) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 7553
                  · have h := check_7425 ⟨n - 7425, by omega⟩
                    have heq : 7425 + (n - 7425) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_7553 ⟨n - 7553, by omega⟩
                    have heq : 7553 + (n - 7553) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
            · by_cases h : n < 8065
              · by_cases h : n < 7809
                · have h := check_7681 ⟨n - 7681, by omega⟩
                  have heq : 7681 + (n - 7681) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 7937
                  · have h := check_7809 ⟨n - 7809, by omega⟩
                    have heq : 7809 + (n - 7809) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_7937 ⟨n - 7937, by omega⟩
                    have heq : 7937 + (n - 7937) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 8193
                · have h := check_8065 ⟨n - 8065, by omega⟩
                  have heq : 8065 + (n - 8065) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 8321
                  · have h := check_8193 ⟨n - 8193, by omega⟩
                    have heq : 8193 + (n - 8193) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_8321 ⟨n - 8321, by omega⟩
                    have heq : 8321 + (n - 8321) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
        · by_cases h : n < 9857
          · by_cases h : n < 9089
            · by_cases h : n < 8705
              · by_cases h : n < 8577
                · have h := check_8449 ⟨n - 8449, by omega⟩
                  have heq : 8449 + (n - 8449) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · have h := check_8577 ⟨n - 8577, by omega⟩
                  have heq : 8577 + (n - 8577) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 8833
                · have h := check_8705 ⟨n - 8705, by omega⟩
                  have heq : 8705 + (n - 8705) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 8961
                  · have h := check_8833 ⟨n - 8833, by omega⟩
                    have heq : 8833 + (n - 8833) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_8961 ⟨n - 8961, by omega⟩
                    have heq : 8961 + (n - 8961) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
            · by_cases h : n < 9473
              · by_cases h : n < 9217
                · have h := check_9089 ⟨n - 9089, by omega⟩
                  have heq : 9089 + (n - 9089) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 9345
                  · have h := check_9217 ⟨n - 9217, by omega⟩
                    have heq : 9217 + (n - 9217) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_9345 ⟨n - 9345, by omega⟩
                    have heq : 9345 + (n - 9345) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 9601
                · have h := check_9473 ⟨n - 9473, by omega⟩
                  have heq : 9473 + (n - 9473) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 9729
                  · have h := check_9601 ⟨n - 9601, by omega⟩
                    have heq : 9601 + (n - 9601) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_9729 ⟨n - 9729, by omega⟩
                    have heq : 9729 + (n - 9729) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
          · by_cases h : n < 10497
            · by_cases h : n < 10113
              · by_cases h : n < 9985
                · have h := check_9857 ⟨n - 9857, by omega⟩
                  have heq : 9857 + (n - 9857) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · have h := check_9985 ⟨n - 9985, by omega⟩
                  have heq : 9985 + (n - 9985) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 10241
                · have h := check_10113 ⟨n - 10113, by omega⟩
                  have heq : 10113 + (n - 10113) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 10369
                  · have h := check_10241 ⟨n - 10241, by omega⟩
                    have heq : 10241 + (n - 10241) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_10369 ⟨n - 10369, by omega⟩
                    have heq : 10369 + (n - 10369) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
            · by_cases h : n < 10881
              · by_cases h : n < 10625
                · have h := check_10497 ⟨n - 10497, by omega⟩
                  have heq : 10497 + (n - 10497) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 10753
                  · have h := check_10625 ⟨n - 10625, by omega⟩
                    have heq : 10625 + (n - 10625) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_10753 ⟨n - 10753, by omega⟩
                    have heq : 10753 + (n - 10753) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 11009
                · have h := check_10881 ⟨n - 10881, by omega⟩
                  have heq : 10881 + (n - 10881) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 11137
                  · have h := check_11009 ⟨n - 11009, by omega⟩
                    have heq : 11009 + (n - 11009) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_11137 ⟨n - 11137, by omega⟩
                    have heq : 11137 + (n - 11137) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
    · by_cases h : n < 16897
      · by_cases h : n < 14081
        · by_cases h : n < 12673
          · by_cases h : n < 11905
            · by_cases h : n < 11521
              · by_cases h : n < 11393
                · have h := check_11265 ⟨n - 11265, by omega⟩
                  have heq : 11265 + (n - 11265) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · have h := check_11393 ⟨n - 11393, by omega⟩
                  have heq : 11393 + (n - 11393) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 11649
                · have h := check_11521 ⟨n - 11521, by omega⟩
                  have heq : 11521 + (n - 11521) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 11777
                  · have h := check_11649 ⟨n - 11649, by omega⟩
                    have heq : 11649 + (n - 11649) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_11777 ⟨n - 11777, by omega⟩
                    have heq : 11777 + (n - 11777) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
            · by_cases h : n < 12289
              · by_cases h : n < 12033
                · have h := check_11905 ⟨n - 11905, by omega⟩
                  have heq : 11905 + (n - 11905) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 12161
                  · have h := check_12033 ⟨n - 12033, by omega⟩
                    have heq : 12033 + (n - 12033) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_12161 ⟨n - 12161, by omega⟩
                    have heq : 12161 + (n - 12161) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 12417
                · have h := check_12289 ⟨n - 12289, by omega⟩
                  have heq : 12289 + (n - 12289) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 12545
                  · have h := check_12417 ⟨n - 12417, by omega⟩
                    have heq : 12417 + (n - 12417) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_12545 ⟨n - 12545, by omega⟩
                    have heq : 12545 + (n - 12545) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
          · by_cases h : n < 13313
            · by_cases h : n < 12929
              · by_cases h : n < 12801
                · have h := check_12673 ⟨n - 12673, by omega⟩
                  have heq : 12673 + (n - 12673) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · have h := check_12801 ⟨n - 12801, by omega⟩
                  have heq : 12801 + (n - 12801) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 13057
                · have h := check_12929 ⟨n - 12929, by omega⟩
                  have heq : 12929 + (n - 12929) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 13185
                  · have h := check_13057 ⟨n - 13057, by omega⟩
                    have heq : 13057 + (n - 13057) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_13185 ⟨n - 13185, by omega⟩
                    have heq : 13185 + (n - 13185) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
            · by_cases h : n < 13697
              · by_cases h : n < 13441
                · have h := check_13313 ⟨n - 13313, by omega⟩
                  have heq : 13313 + (n - 13313) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 13569
                  · have h := check_13441 ⟨n - 13441, by omega⟩
                    have heq : 13441 + (n - 13441) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_13569 ⟨n - 13569, by omega⟩
                    have heq : 13569 + (n - 13569) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 13825
                · have h := check_13697 ⟨n - 13697, by omega⟩
                  have heq : 13697 + (n - 13697) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 13953
                  · have h := check_13825 ⟨n - 13825, by omega⟩
                    have heq : 13825 + (n - 13825) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_13953 ⟨n - 13953, by omega⟩
                    have heq : 13953 + (n - 13953) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
        · by_cases h : n < 15489
          · by_cases h : n < 14721
            · by_cases h : n < 14337
              · by_cases h : n < 14209
                · have h := check_14081 ⟨n - 14081, by omega⟩
                  have heq : 14081 + (n - 14081) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · have h := check_14209 ⟨n - 14209, by omega⟩
                  have heq : 14209 + (n - 14209) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 14465
                · have h := check_14337 ⟨n - 14337, by omega⟩
                  have heq : 14337 + (n - 14337) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 14593
                  · have h := check_14465 ⟨n - 14465, by omega⟩
                    have heq : 14465 + (n - 14465) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_14593 ⟨n - 14593, by omega⟩
                    have heq : 14593 + (n - 14593) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
            · by_cases h : n < 15105
              · by_cases h : n < 14849
                · have h := check_14721 ⟨n - 14721, by omega⟩
                  have heq : 14721 + (n - 14721) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 14977
                  · have h := check_14849 ⟨n - 14849, by omega⟩
                    have heq : 14849 + (n - 14849) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_14977 ⟨n - 14977, by omega⟩
                    have heq : 14977 + (n - 14977) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 15233
                · have h := check_15105 ⟨n - 15105, by omega⟩
                  have heq : 15105 + (n - 15105) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 15361
                  · have h := check_15233 ⟨n - 15233, by omega⟩
                    have heq : 15233 + (n - 15233) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_15361 ⟨n - 15361, by omega⟩
                    have heq : 15361 + (n - 15361) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
          · by_cases h : n < 16129
            · by_cases h : n < 15745
              · by_cases h : n < 15617
                · have h := check_15489 ⟨n - 15489, by omega⟩
                  have heq : 15489 + (n - 15489) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · have h := check_15617 ⟨n - 15617, by omega⟩
                  have heq : 15617 + (n - 15617) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 15873
                · have h := check_15745 ⟨n - 15745, by omega⟩
                  have heq : 15745 + (n - 15745) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 16001
                  · have h := check_15873 ⟨n - 15873, by omega⟩
                    have heq : 15873 + (n - 15873) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_16001 ⟨n - 16001, by omega⟩
                    have heq : 16001 + (n - 16001) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
            · by_cases h : n < 16513
              · by_cases h : n < 16257
                · have h := check_16129 ⟨n - 16129, by omega⟩
                  have heq : 16129 + (n - 16129) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 16385
                  · have h := check_16257 ⟨n - 16257, by omega⟩
                    have heq : 16257 + (n - 16257) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_16385 ⟨n - 16385, by omega⟩
                    have heq : 16385 + (n - 16385) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 16641
                · have h := check_16513 ⟨n - 16513, by omega⟩
                  have heq : 16513 + (n - 16513) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 16769
                  · have h := check_16641 ⟨n - 16641, by omega⟩
                    have heq : 16641 + (n - 16641) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_16769 ⟨n - 16769, by omega⟩
                    have heq : 16769 + (n - 16769) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
      · by_cases h : n < 19713
        · by_cases h : n < 18305
          · by_cases h : n < 17537
            · by_cases h : n < 17153
              · by_cases h : n < 17025
                · have h := check_16897 ⟨n - 16897, by omega⟩
                  have heq : 16897 + (n - 16897) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · have h := check_17025 ⟨n - 17025, by omega⟩
                  have heq : 17025 + (n - 17025) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 17281
                · have h := check_17153 ⟨n - 17153, by omega⟩
                  have heq : 17153 + (n - 17153) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 17409
                  · have h := check_17281 ⟨n - 17281, by omega⟩
                    have heq : 17281 + (n - 17281) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_17409 ⟨n - 17409, by omega⟩
                    have heq : 17409 + (n - 17409) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
            · by_cases h : n < 17921
              · by_cases h : n < 17665
                · have h := check_17537 ⟨n - 17537, by omega⟩
                  have heq : 17537 + (n - 17537) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 17793
                  · have h := check_17665 ⟨n - 17665, by omega⟩
                    have heq : 17665 + (n - 17665) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_17793 ⟨n - 17793, by omega⟩
                    have heq : 17793 + (n - 17793) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 18049
                · have h := check_17921 ⟨n - 17921, by omega⟩
                  have heq : 17921 + (n - 17921) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 18177
                  · have h := check_18049 ⟨n - 18049, by omega⟩
                    have heq : 18049 + (n - 18049) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_18177 ⟨n - 18177, by omega⟩
                    have heq : 18177 + (n - 18177) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
          · by_cases h : n < 18945
            · by_cases h : n < 18561
              · by_cases h : n < 18433
                · have h := check_18305 ⟨n - 18305, by omega⟩
                  have heq : 18305 + (n - 18305) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · have h := check_18433 ⟨n - 18433, by omega⟩
                  have heq : 18433 + (n - 18433) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 18689
                · have h := check_18561 ⟨n - 18561, by omega⟩
                  have heq : 18561 + (n - 18561) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 18817
                  · have h := check_18689 ⟨n - 18689, by omega⟩
                    have heq : 18689 + (n - 18689) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_18817 ⟨n - 18817, by omega⟩
                    have heq : 18817 + (n - 18817) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
            · by_cases h : n < 19329
              · by_cases h : n < 19073
                · have h := check_18945 ⟨n - 18945, by omega⟩
                  have heq : 18945 + (n - 18945) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 19201
                  · have h := check_19073 ⟨n - 19073, by omega⟩
                    have heq : 19073 + (n - 19073) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_19201 ⟨n - 19201, by omega⟩
                    have heq : 19201 + (n - 19201) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 19457
                · have h := check_19329 ⟨n - 19329, by omega⟩
                  have heq : 19329 + (n - 19329) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 19585
                  · have h := check_19457 ⟨n - 19457, by omega⟩
                    have heq : 19457 + (n - 19457) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_19585 ⟨n - 19585, by omega⟩
                    have heq : 19585 + (n - 19585) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
        · by_cases h : n < 21121
          · by_cases h : n < 20353
            · by_cases h : n < 19969
              · by_cases h : n < 19841
                · have h := check_19713 ⟨n - 19713, by omega⟩
                  have heq : 19713 + (n - 19713) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · have h := check_19841 ⟨n - 19841, by omega⟩
                  have heq : 19841 + (n - 19841) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 20097
                · have h := check_19969 ⟨n - 19969, by omega⟩
                  have heq : 19969 + (n - 19969) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 20225
                  · have h := check_20097 ⟨n - 20097, by omega⟩
                    have heq : 20097 + (n - 20097) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_20225 ⟨n - 20225, by omega⟩
                    have heq : 20225 + (n - 20225) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
            · by_cases h : n < 20737
              · by_cases h : n < 20481
                · have h := check_20353 ⟨n - 20353, by omega⟩
                  have heq : 20353 + (n - 20353) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 20609
                  · have h := check_20481 ⟨n - 20481, by omega⟩
                    have heq : 20481 + (n - 20481) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_20609 ⟨n - 20609, by omega⟩
                    have heq : 20609 + (n - 20609) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 20865
                · have h := check_20737 ⟨n - 20737, by omega⟩
                  have heq : 20737 + (n - 20737) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 20993
                  · have h := check_20865 ⟨n - 20865, by omega⟩
                    have heq : 20865 + (n - 20865) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_20993 ⟨n - 20993, by omega⟩
                    have heq : 20993 + (n - 20993) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
          · by_cases h : n < 21761
            · by_cases h : n < 21377
              · by_cases h : n < 21249
                · have h := check_21121 ⟨n - 21121, by omega⟩
                  have heq : 21121 + (n - 21121) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · have h := check_21249 ⟨n - 21249, by omega⟩
                  have heq : 21249 + (n - 21249) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 21505
                · have h := check_21377 ⟨n - 21377, by omega⟩
                  have heq : 21377 + (n - 21377) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 21633
                  · have h := check_21505 ⟨n - 21505, by omega⟩
                    have heq : 21505 + (n - 21505) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_21633 ⟨n - 21633, by omega⟩
                    have heq : 21633 + (n - 21633) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
            · by_cases h : n < 22145
              · by_cases h : n < 21889
                · have h := check_21761 ⟨n - 21761, by omega⟩
                  have heq : 21761 + (n - 21761) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 22017
                  · have h := check_21889 ⟨n - 21889, by omega⟩
                    have heq : 21889 + (n - 21889) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_22017 ⟨n - 22017, by omega⟩
                    have heq : 22017 + (n - 22017) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 22273
                · have h := check_22145 ⟨n - 22145, by omega⟩
                  have heq : 22145 + (n - 22145) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 22401
                  · have h := check_22273 ⟨n - 22273, by omega⟩
                    have heq : 22273 + (n - 22273) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_22401 ⟨n - 22401, by omega⟩
                    have heq : 22401 + (n - 22401) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
  · by_cases h : n < 33793
    · by_cases h : n < 28161
      · by_cases h : n < 25345
        · by_cases h : n < 23937
          · by_cases h : n < 23169
            · by_cases h : n < 22785
              · by_cases h : n < 22657
                · have h := check_22529 ⟨n - 22529, by omega⟩
                  have heq : 22529 + (n - 22529) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · have h := check_22657 ⟨n - 22657, by omega⟩
                  have heq : 22657 + (n - 22657) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 22913
                · have h := check_22785 ⟨n - 22785, by omega⟩
                  have heq : 22785 + (n - 22785) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 23041
                  · have h := check_22913 ⟨n - 22913, by omega⟩
                    have heq : 22913 + (n - 22913) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_23041 ⟨n - 23041, by omega⟩
                    have heq : 23041 + (n - 23041) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
            · by_cases h : n < 23553
              · by_cases h : n < 23297
                · have h := check_23169 ⟨n - 23169, by omega⟩
                  have heq : 23169 + (n - 23169) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 23425
                  · have h := check_23297 ⟨n - 23297, by omega⟩
                    have heq : 23297 + (n - 23297) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_23425 ⟨n - 23425, by omega⟩
                    have heq : 23425 + (n - 23425) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 23681
                · have h := check_23553 ⟨n - 23553, by omega⟩
                  have heq : 23553 + (n - 23553) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 23809
                  · have h := check_23681 ⟨n - 23681, by omega⟩
                    have heq : 23681 + (n - 23681) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_23809 ⟨n - 23809, by omega⟩
                    have heq : 23809 + (n - 23809) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
          · by_cases h : n < 24577
            · by_cases h : n < 24193
              · by_cases h : n < 24065
                · have h := check_23937 ⟨n - 23937, by omega⟩
                  have heq : 23937 + (n - 23937) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · have h := check_24065 ⟨n - 24065, by omega⟩
                  have heq : 24065 + (n - 24065) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 24321
                · have h := check_24193 ⟨n - 24193, by omega⟩
                  have heq : 24193 + (n - 24193) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 24449
                  · have h := check_24321 ⟨n - 24321, by omega⟩
                    have heq : 24321 + (n - 24321) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_24449 ⟨n - 24449, by omega⟩
                    have heq : 24449 + (n - 24449) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
            · by_cases h : n < 24961
              · by_cases h : n < 24705
                · have h := check_24577 ⟨n - 24577, by omega⟩
                  have heq : 24577 + (n - 24577) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 24833
                  · have h := check_24705 ⟨n - 24705, by omega⟩
                    have heq : 24705 + (n - 24705) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_24833 ⟨n - 24833, by omega⟩
                    have heq : 24833 + (n - 24833) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 25089
                · have h := check_24961 ⟨n - 24961, by omega⟩
                  have heq : 24961 + (n - 24961) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 25217
                  · have h := check_25089 ⟨n - 25089, by omega⟩
                    have heq : 25089 + (n - 25089) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_25217 ⟨n - 25217, by omega⟩
                    have heq : 25217 + (n - 25217) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
        · by_cases h : n < 26753
          · by_cases h : n < 25985
            · by_cases h : n < 25601
              · by_cases h : n < 25473
                · have h := check_25345 ⟨n - 25345, by omega⟩
                  have heq : 25345 + (n - 25345) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · have h := check_25473 ⟨n - 25473, by omega⟩
                  have heq : 25473 + (n - 25473) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 25729
                · have h := check_25601 ⟨n - 25601, by omega⟩
                  have heq : 25601 + (n - 25601) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 25857
                  · have h := check_25729 ⟨n - 25729, by omega⟩
                    have heq : 25729 + (n - 25729) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_25857 ⟨n - 25857, by omega⟩
                    have heq : 25857 + (n - 25857) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
            · by_cases h : n < 26369
              · by_cases h : n < 26113
                · have h := check_25985 ⟨n - 25985, by omega⟩
                  have heq : 25985 + (n - 25985) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 26241
                  · have h := check_26113 ⟨n - 26113, by omega⟩
                    have heq : 26113 + (n - 26113) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_26241 ⟨n - 26241, by omega⟩
                    have heq : 26241 + (n - 26241) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 26497
                · have h := check_26369 ⟨n - 26369, by omega⟩
                  have heq : 26369 + (n - 26369) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 26625
                  · have h := check_26497 ⟨n - 26497, by omega⟩
                    have heq : 26497 + (n - 26497) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_26625 ⟨n - 26625, by omega⟩
                    have heq : 26625 + (n - 26625) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
          · by_cases h : n < 27393
            · by_cases h : n < 27009
              · by_cases h : n < 26881
                · have h := check_26753 ⟨n - 26753, by omega⟩
                  have heq : 26753 + (n - 26753) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · have h := check_26881 ⟨n - 26881, by omega⟩
                  have heq : 26881 + (n - 26881) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 27137
                · have h := check_27009 ⟨n - 27009, by omega⟩
                  have heq : 27009 + (n - 27009) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 27265
                  · have h := check_27137 ⟨n - 27137, by omega⟩
                    have heq : 27137 + (n - 27137) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_27265 ⟨n - 27265, by omega⟩
                    have heq : 27265 + (n - 27265) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
            · by_cases h : n < 27777
              · by_cases h : n < 27521
                · have h := check_27393 ⟨n - 27393, by omega⟩
                  have heq : 27393 + (n - 27393) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 27649
                  · have h := check_27521 ⟨n - 27521, by omega⟩
                    have heq : 27521 + (n - 27521) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_27649 ⟨n - 27649, by omega⟩
                    have heq : 27649 + (n - 27649) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 27905
                · have h := check_27777 ⟨n - 27777, by omega⟩
                  have heq : 27777 + (n - 27777) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 28033
                  · have h := check_27905 ⟨n - 27905, by omega⟩
                    have heq : 27905 + (n - 27905) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_28033 ⟨n - 28033, by omega⟩
                    have heq : 28033 + (n - 28033) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
      · by_cases h : n < 30977
        · by_cases h : n < 29569
          · by_cases h : n < 28801
            · by_cases h : n < 28417
              · by_cases h : n < 28289
                · have h := check_28161 ⟨n - 28161, by omega⟩
                  have heq : 28161 + (n - 28161) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · have h := check_28289 ⟨n - 28289, by omega⟩
                  have heq : 28289 + (n - 28289) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 28545
                · have h := check_28417 ⟨n - 28417, by omega⟩
                  have heq : 28417 + (n - 28417) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 28673
                  · have h := check_28545 ⟨n - 28545, by omega⟩
                    have heq : 28545 + (n - 28545) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_28673 ⟨n - 28673, by omega⟩
                    have heq : 28673 + (n - 28673) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
            · by_cases h : n < 29185
              · by_cases h : n < 28929
                · have h := check_28801 ⟨n - 28801, by omega⟩
                  have heq : 28801 + (n - 28801) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 29057
                  · have h := check_28929 ⟨n - 28929, by omega⟩
                    have heq : 28929 + (n - 28929) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_29057 ⟨n - 29057, by omega⟩
                    have heq : 29057 + (n - 29057) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 29313
                · have h := check_29185 ⟨n - 29185, by omega⟩
                  have heq : 29185 + (n - 29185) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 29441
                  · have h := check_29313 ⟨n - 29313, by omega⟩
                    have heq : 29313 + (n - 29313) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_29441 ⟨n - 29441, by omega⟩
                    have heq : 29441 + (n - 29441) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
          · by_cases h : n < 30209
            · by_cases h : n < 29825
              · by_cases h : n < 29697
                · have h := check_29569 ⟨n - 29569, by omega⟩
                  have heq : 29569 + (n - 29569) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · have h := check_29697 ⟨n - 29697, by omega⟩
                  have heq : 29697 + (n - 29697) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 29953
                · have h := check_29825 ⟨n - 29825, by omega⟩
                  have heq : 29825 + (n - 29825) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 30081
                  · have h := check_29953 ⟨n - 29953, by omega⟩
                    have heq : 29953 + (n - 29953) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_30081 ⟨n - 30081, by omega⟩
                    have heq : 30081 + (n - 30081) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
            · by_cases h : n < 30593
              · by_cases h : n < 30337
                · have h := check_30209 ⟨n - 30209, by omega⟩
                  have heq : 30209 + (n - 30209) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 30465
                  · have h := check_30337 ⟨n - 30337, by omega⟩
                    have heq : 30337 + (n - 30337) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_30465 ⟨n - 30465, by omega⟩
                    have heq : 30465 + (n - 30465) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 30721
                · have h := check_30593 ⟨n - 30593, by omega⟩
                  have heq : 30593 + (n - 30593) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 30849
                  · have h := check_30721 ⟨n - 30721, by omega⟩
                    have heq : 30721 + (n - 30721) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_30849 ⟨n - 30849, by omega⟩
                    have heq : 30849 + (n - 30849) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
        · by_cases h : n < 32385
          · by_cases h : n < 31617
            · by_cases h : n < 31233
              · by_cases h : n < 31105
                · have h := check_30977 ⟨n - 30977, by omega⟩
                  have heq : 30977 + (n - 30977) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · have h := check_31105 ⟨n - 31105, by omega⟩
                  have heq : 31105 + (n - 31105) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 31361
                · have h := check_31233 ⟨n - 31233, by omega⟩
                  have heq : 31233 + (n - 31233) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 31489
                  · have h := check_31361 ⟨n - 31361, by omega⟩
                    have heq : 31361 + (n - 31361) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_31489 ⟨n - 31489, by omega⟩
                    have heq : 31489 + (n - 31489) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
            · by_cases h : n < 32001
              · by_cases h : n < 31745
                · have h := check_31617 ⟨n - 31617, by omega⟩
                  have heq : 31617 + (n - 31617) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 31873
                  · have h := check_31745 ⟨n - 31745, by omega⟩
                    have heq : 31745 + (n - 31745) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_31873 ⟨n - 31873, by omega⟩
                    have heq : 31873 + (n - 31873) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 32129
                · have h := check_32001 ⟨n - 32001, by omega⟩
                  have heq : 32001 + (n - 32001) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 32257
                  · have h := check_32129 ⟨n - 32129, by omega⟩
                    have heq : 32129 + (n - 32129) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_32257 ⟨n - 32257, by omega⟩
                    have heq : 32257 + (n - 32257) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
          · by_cases h : n < 33025
            · by_cases h : n < 32641
              · by_cases h : n < 32513
                · have h := check_32385 ⟨n - 32385, by omega⟩
                  have heq : 32385 + (n - 32385) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · have h := check_32513 ⟨n - 32513, by omega⟩
                  have heq : 32513 + (n - 32513) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 32769
                · have h := check_32641 ⟨n - 32641, by omega⟩
                  have heq : 32641 + (n - 32641) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 32897
                  · have h := check_32769 ⟨n - 32769, by omega⟩
                    have heq : 32769 + (n - 32769) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_32897 ⟨n - 32897, by omega⟩
                    have heq : 32897 + (n - 32897) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
            · by_cases h : n < 33409
              · by_cases h : n < 33153
                · have h := check_33025 ⟨n - 33025, by omega⟩
                  have heq : 33025 + (n - 33025) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 33281
                  · have h := check_33153 ⟨n - 33153, by omega⟩
                    have heq : 33153 + (n - 33153) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_33281 ⟨n - 33281, by omega⟩
                    have heq : 33281 + (n - 33281) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 33537
                · have h := check_33409 ⟨n - 33409, by omega⟩
                  have heq : 33409 + (n - 33409) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 33665
                  · have h := check_33537 ⟨n - 33537, by omega⟩
                    have heq : 33537 + (n - 33537) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_33665 ⟨n - 33665, by omega⟩
                    have heq : 33665 + (n - 33665) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
    · by_cases h : n < 39425
      · by_cases h : n < 36609
        · by_cases h : n < 35201
          · by_cases h : n < 34433
            · by_cases h : n < 34049
              · by_cases h : n < 33921
                · have h := check_33793 ⟨n - 33793, by omega⟩
                  have heq : 33793 + (n - 33793) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · have h := check_33921 ⟨n - 33921, by omega⟩
                  have heq : 33921 + (n - 33921) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 34177
                · have h := check_34049 ⟨n - 34049, by omega⟩
                  have heq : 34049 + (n - 34049) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 34305
                  · have h := check_34177 ⟨n - 34177, by omega⟩
                    have heq : 34177 + (n - 34177) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_34305 ⟨n - 34305, by omega⟩
                    have heq : 34305 + (n - 34305) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
            · by_cases h : n < 34817
              · by_cases h : n < 34561
                · have h := check_34433 ⟨n - 34433, by omega⟩
                  have heq : 34433 + (n - 34433) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 34689
                  · have h := check_34561 ⟨n - 34561, by omega⟩
                    have heq : 34561 + (n - 34561) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_34689 ⟨n - 34689, by omega⟩
                    have heq : 34689 + (n - 34689) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 34945
                · have h := check_34817 ⟨n - 34817, by omega⟩
                  have heq : 34817 + (n - 34817) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 35073
                  · have h := check_34945 ⟨n - 34945, by omega⟩
                    have heq : 34945 + (n - 34945) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_35073 ⟨n - 35073, by omega⟩
                    have heq : 35073 + (n - 35073) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
          · by_cases h : n < 35841
            · by_cases h : n < 35457
              · by_cases h : n < 35329
                · have h := check_35201 ⟨n - 35201, by omega⟩
                  have heq : 35201 + (n - 35201) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · have h := check_35329 ⟨n - 35329, by omega⟩
                  have heq : 35329 + (n - 35329) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 35585
                · have h := check_35457 ⟨n - 35457, by omega⟩
                  have heq : 35457 + (n - 35457) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 35713
                  · have h := check_35585 ⟨n - 35585, by omega⟩
                    have heq : 35585 + (n - 35585) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_35713 ⟨n - 35713, by omega⟩
                    have heq : 35713 + (n - 35713) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
            · by_cases h : n < 36225
              · by_cases h : n < 35969
                · have h := check_35841 ⟨n - 35841, by omega⟩
                  have heq : 35841 + (n - 35841) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 36097
                  · have h := check_35969 ⟨n - 35969, by omega⟩
                    have heq : 35969 + (n - 35969) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_36097 ⟨n - 36097, by omega⟩
                    have heq : 36097 + (n - 36097) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 36353
                · have h := check_36225 ⟨n - 36225, by omega⟩
                  have heq : 36225 + (n - 36225) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 36481
                  · have h := check_36353 ⟨n - 36353, by omega⟩
                    have heq : 36353 + (n - 36353) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_36481 ⟨n - 36481, by omega⟩
                    have heq : 36481 + (n - 36481) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
        · by_cases h : n < 38017
          · by_cases h : n < 37249
            · by_cases h : n < 36865
              · by_cases h : n < 36737
                · have h := check_36609 ⟨n - 36609, by omega⟩
                  have heq : 36609 + (n - 36609) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · have h := check_36737 ⟨n - 36737, by omega⟩
                  have heq : 36737 + (n - 36737) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 36993
                · have h := check_36865 ⟨n - 36865, by omega⟩
                  have heq : 36865 + (n - 36865) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 37121
                  · have h := check_36993 ⟨n - 36993, by omega⟩
                    have heq : 36993 + (n - 36993) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_37121 ⟨n - 37121, by omega⟩
                    have heq : 37121 + (n - 37121) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
            · by_cases h : n < 37633
              · by_cases h : n < 37377
                · have h := check_37249 ⟨n - 37249, by omega⟩
                  have heq : 37249 + (n - 37249) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 37505
                  · have h := check_37377 ⟨n - 37377, by omega⟩
                    have heq : 37377 + (n - 37377) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_37505 ⟨n - 37505, by omega⟩
                    have heq : 37505 + (n - 37505) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 37761
                · have h := check_37633 ⟨n - 37633, by omega⟩
                  have heq : 37633 + (n - 37633) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 37889
                  · have h := check_37761 ⟨n - 37761, by omega⟩
                    have heq : 37761 + (n - 37761) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_37889 ⟨n - 37889, by omega⟩
                    have heq : 37889 + (n - 37889) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
          · by_cases h : n < 38657
            · by_cases h : n < 38273
              · by_cases h : n < 38145
                · have h := check_38017 ⟨n - 38017, by omega⟩
                  have heq : 38017 + (n - 38017) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · have h := check_38145 ⟨n - 38145, by omega⟩
                  have heq : 38145 + (n - 38145) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 38401
                · have h := check_38273 ⟨n - 38273, by omega⟩
                  have heq : 38273 + (n - 38273) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 38529
                  · have h := check_38401 ⟨n - 38401, by omega⟩
                    have heq : 38401 + (n - 38401) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_38529 ⟨n - 38529, by omega⟩
                    have heq : 38529 + (n - 38529) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
            · by_cases h : n < 39041
              · by_cases h : n < 38785
                · have h := check_38657 ⟨n - 38657, by omega⟩
                  have heq : 38657 + (n - 38657) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 38913
                  · have h := check_38785 ⟨n - 38785, by omega⟩
                    have heq : 38785 + (n - 38785) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_38913 ⟨n - 38913, by omega⟩
                    have heq : 38913 + (n - 38913) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 39169
                · have h := check_39041 ⟨n - 39041, by omega⟩
                  have heq : 39041 + (n - 39041) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 39297
                  · have h := check_39169 ⟨n - 39169, by omega⟩
                    have heq : 39169 + (n - 39169) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_39297 ⟨n - 39297, by omega⟩
                    have heq : 39297 + (n - 39297) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
      · by_cases h : n < 42241
        · by_cases h : n < 40833
          · by_cases h : n < 40065
            · by_cases h : n < 39681
              · by_cases h : n < 39553
                · have h := check_39425 ⟨n - 39425, by omega⟩
                  have heq : 39425 + (n - 39425) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · have h := check_39553 ⟨n - 39553, by omega⟩
                  have heq : 39553 + (n - 39553) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 39809
                · have h := check_39681 ⟨n - 39681, by omega⟩
                  have heq : 39681 + (n - 39681) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 39937
                  · have h := check_39809 ⟨n - 39809, by omega⟩
                    have heq : 39809 + (n - 39809) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_39937 ⟨n - 39937, by omega⟩
                    have heq : 39937 + (n - 39937) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
            · by_cases h : n < 40449
              · by_cases h : n < 40193
                · have h := check_40065 ⟨n - 40065, by omega⟩
                  have heq : 40065 + (n - 40065) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 40321
                  · have h := check_40193 ⟨n - 40193, by omega⟩
                    have heq : 40193 + (n - 40193) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_40321 ⟨n - 40321, by omega⟩
                    have heq : 40321 + (n - 40321) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 40577
                · have h := check_40449 ⟨n - 40449, by omega⟩
                  have heq : 40449 + (n - 40449) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 40705
                  · have h := check_40577 ⟨n - 40577, by omega⟩
                    have heq : 40577 + (n - 40577) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_40705 ⟨n - 40705, by omega⟩
                    have heq : 40705 + (n - 40705) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
          · by_cases h : n < 41473
            · by_cases h : n < 41089
              · by_cases h : n < 40961
                · have h := check_40833 ⟨n - 40833, by omega⟩
                  have heq : 40833 + (n - 40833) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · have h := check_40961 ⟨n - 40961, by omega⟩
                  have heq : 40961 + (n - 40961) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 41217
                · have h := check_41089 ⟨n - 41089, by omega⟩
                  have heq : 41089 + (n - 41089) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 41345
                  · have h := check_41217 ⟨n - 41217, by omega⟩
                    have heq : 41217 + (n - 41217) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_41345 ⟨n - 41345, by omega⟩
                    have heq : 41345 + (n - 41345) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
            · by_cases h : n < 41857
              · by_cases h : n < 41601
                · have h := check_41473 ⟨n - 41473, by omega⟩
                  have heq : 41473 + (n - 41473) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 41729
                  · have h := check_41601 ⟨n - 41601, by omega⟩
                    have heq : 41601 + (n - 41601) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_41729 ⟨n - 41729, by omega⟩
                    have heq : 41729 + (n - 41729) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 41985
                · have h := check_41857 ⟨n - 41857, by omega⟩
                  have heq : 41857 + (n - 41857) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 42113
                  · have h := check_41985 ⟨n - 41985, by omega⟩
                    have heq : 41985 + (n - 41985) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_42113 ⟨n - 42113, by omega⟩
                    have heq : 42113 + (n - 42113) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
        · by_cases h : n < 43649
          · by_cases h : n < 42881
            · by_cases h : n < 42497
              · by_cases h : n < 42369
                · have h := check_42241 ⟨n - 42241, by omega⟩
                  have heq : 42241 + (n - 42241) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · have h := check_42369 ⟨n - 42369, by omega⟩
                  have heq : 42369 + (n - 42369) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 42625
                · have h := check_42497 ⟨n - 42497, by omega⟩
                  have heq : 42497 + (n - 42497) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 42753
                  · have h := check_42625 ⟨n - 42625, by omega⟩
                    have heq : 42625 + (n - 42625) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_42753 ⟨n - 42753, by omega⟩
                    have heq : 42753 + (n - 42753) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
            · by_cases h : n < 43265
              · by_cases h : n < 43009
                · have h := check_42881 ⟨n - 42881, by omega⟩
                  have heq : 42881 + (n - 42881) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 43137
                  · have h := check_43009 ⟨n - 43009, by omega⟩
                    have heq : 43009 + (n - 43009) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_43137 ⟨n - 43137, by omega⟩
                    have heq : 43137 + (n - 43137) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 43393
                · have h := check_43265 ⟨n - 43265, by omega⟩
                  have heq : 43265 + (n - 43265) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 43521
                  · have h := check_43393 ⟨n - 43393, by omega⟩
                    have heq : 43393 + (n - 43393) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_43521 ⟨n - 43521, by omega⟩
                    have heq : 43521 + (n - 43521) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
          · by_cases h : n < 44289
            · by_cases h : n < 43905
              · by_cases h : n < 43777
                · have h := check_43649 ⟨n - 43649, by omega⟩
                  have heq : 43649 + (n - 43649) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · have h := check_43777 ⟨n - 43777, by omega⟩
                  have heq : 43777 + (n - 43777) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 44033
                · have h := check_43905 ⟨n - 43905, by omega⟩
                  have heq : 43905 + (n - 43905) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 44161
                  · have h := check_44033 ⟨n - 44033, by omega⟩
                    have heq : 44033 + (n - 44033) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_44161 ⟨n - 44161, by omega⟩
                    have heq : 44161 + (n - 44161) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
            · by_cases h : n < 44673
              · by_cases h : n < 44417
                · have h := check_44289 ⟨n - 44289, by omega⟩
                  have heq : 44289 + (n - 44289) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 44545
                  · have h := check_44417 ⟨n - 44417, by omega⟩
                    have heq : 44417 + (n - 44417) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_44545 ⟨n - 44545, by omega⟩
                    have heq : 44545 + (n - 44545) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
              · by_cases h : n < 44801
                · have h := check_44673 ⟨n - 44673, by omega⟩
                  have heq : 44673 + (n - 44673) = n := by omega
                  rw [heq] at h
                  exact h.resolve_right (fun hnc => hnc hc)
                · by_cases h : n < 44929
                  · have h := check_44801 ⟨n - 44801, by omega⟩
                    have heq : 44801 + (n - 44801) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
                  · have h := check_44929 ⟨n - 44929, by omega⟩
                    have heq : 44929 + (n - 44929) = n := by omega
                    rw [heq] at h
                    exact h.resolve_right (fun hnc => hnc hc)
