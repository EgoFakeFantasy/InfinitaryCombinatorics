import Formalizations.CHBracket.RamseyEmbedding

/-!
# Canonical pairing below an initial ordinal

Sort pairs by the maximum and then lexicographically. Every principal
initial segment fits inside a bounded square, even at a singular
cardinal. Its order type can therefore be read by a κ-model from a
short enumeration.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

variable {κ : Cardinal.{0}}
abbrev Points (κ : Cardinal.{0}) := Stage κ × Stage κ

def key : Points κ ↪ Stage κ ×ₗ (Stage κ ×ₗ Stage κ) :=
  ⟨fun p => toLex (max p.1 p.2,toLex p),
    fun _ _ h => toLex.injective (congrArg Prod.snd (toLex.injective h))⟩

def precedes (p q : Points κ) := key p < key q

instance ordered_pairs : IsWellOrder (Points κ) precedes :=
  (RelEmbedding.preimage key (· < ·)).isWellOrder

theorem order_iff (p q : Points κ) :
    precedes p q ↔ max p.1 p.2 < max q.1 q.2 ∨
      max p.1 p.2 = max q.1 q.2 ∧ (p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 < q.2) := by
  rw [precedes,Prod.Lex.lt_iff,Prod.Lex.lt_iff]
  rfl

variable (u : ℵ₀ < κ)

theorem noMax (u : ℵ₀ < κ) : NoMaxOrder (Stage κ) := by
  rw [← Ordinal.isSuccPrelimit_type_lt_iff,Ordinal.type_toType]
  exact (isSuccLimit_ord u.le).isSuccPrelimit

include u in
theorem rank_below (p : Points κ) : Ordinal.typein precedes p < κ.ord := by
  let := noMax u
  obtain ⟨q,hq⟩ := exists_gt (max p.1 p.2)
  rw [lt_ord,Ordinal.card_typein]
  have sub (x : Points κ) (hx : precedes x p) : x ∈ (Iio q ×ˢ Iio q) := by
    have l : max x.1 x.2 ≤ max p.1 p.2 :=
      ((order_iff x p).mp hx).elim le_of_lt (fun h => h.1.le)
    exact max_lt_iff.mp (l.trans_lt hq)
  have le : #{ x // precedes x p } ≤ #(Iio q ×ˢ Iio q) :=
    (Set.embeddingOfSubset {x | precedes x p} (Iio q ×ˢ Iio q) (fun {x} t => sub x t)).cardinal_le
  rw [mk_setProd] at le
  exact le.trans_lt (mul_lt_of_lt u.le (Hull.initial q) (Hull.initial q))

theorem hasIndex (u : ℵ₀ < κ) (p : Points κ) :
    ∃ i : Stage κ, Ordinal.typein (fun x y : Stage κ => x < y) i = Ordinal.typein precedes p :=
  Ordinal.typein_surj (fun x y : Stage κ => x < y)
    ((rank_below u p).trans_eq (Ordinal.type_toType κ.ord).symm)

def serial (p : Points κ) : Stage κ := (hasIndex u p).choose

theorem serial_type (p : Points κ) :
    Ordinal.typein (fun x y : Stage κ => x < y) (serial u p) = Ordinal.typein precedes p :=
  (hasIndex u p).choose_spec

theorem serial_lt (p q : Points κ) : serial u p < serial u q ↔ precedes p q := by
  rw [← Ordinal.typein_lt_typein (fun x y : Stage κ => x < y),serial_type,serial_type,Ordinal.typein_lt_typein]

theorem serial_bijective : Function.Bijective (serial u) := by
  constructor
  · intro p q e
    apply Ordinal.typein_injective precedes
    rw [← serial_type u p,← serial_type u q,e]
  intro i
  have l : κ.ord ≤ Ordinal.type (precedes (κ := κ)) := by
    rw [ord_le,Ordinal.card_type,mk_prod]
    simp only [Stage,lift_id,mk_ord_toType,mul_eq_self u.le,le_refl]
  obtain ⟨p,hp⟩ := Ordinal.typein_surj precedes ((Ordinal.typein_lt_self i).trans_le l)
  exact ⟨p,Ordinal.typein_injective (fun x y : Stage κ => x < y) ((serial_type u p).trans hp)⟩

def codec : Points κ ≃ Stage κ := Equiv.ofBijective _ (serial_bijective u)

theorem codec_lt (p q : Points κ) : codec u p < codec u q ↔ precedes p q :=
  serial_lt u p q

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
