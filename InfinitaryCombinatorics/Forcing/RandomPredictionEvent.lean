import InfinitaryCombinatorics.Forcing.RandomTable

/-! A Borel event testing eventual prediction on a real and a table.
Uniqueness of table entries on a section suffices for nullity. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

namespace Random.Product
open MeasureTheory MeasurableSpace ProbabilityTheory Cichon Filter
open scoped ENNReal

variable {I : Type}

variable {code : Bits → ℕ → ℕ}

def wrong (code : Bits → ℕ → ℕ) (e : Query → ℕ) (n : ℕ) (s : Fin n → ℕ) (a : ℕ) :
    Set (Bits × Bits) :=
  {z | z.1 (e (.inl n)) = true} ∩ (⋂ j : Fin n, {z | code z.2 j = s j}) ∩
    {z | code z.2 n = a} ∩ {z | z.1 (e (.inr ⟨n,s,a⟩)) = true}ᶜ

def successTail (code : Bits → ℕ → ℕ) (e : Query → ℕ) (k : ℕ) : Set (Bits × Bits) :=
  ⋂ n : Set.Ici k, ⋂ s, ⋂ a, (wrong code e n.val s a)ᶜ

theorem successTail_meas (m : Measurable code) (e : Query → ℕ) (k : ℕ) :
    MeasurableSet (successTail code e k) := by
  have first (t : Query) : MeasurableSet {z : Bits × Bits | z.1 (e t) = true} :=
    (show Measurable (fun z : Bits × Bits => z.1 (e t)) from
      (measurable_pi_apply (e t)).comp measurable_fst) (measurableSet_singleton true)
  have second (j a : ℕ) : MeasurableSet {z : Bits × Bits | code z.2 j = a} :=
    (((measurable_pi_apply j).comp m).comp measurable_snd) (measurableSet_singleton a)
  exact MeasurableSet.iInter fun n : Set.Ici k => MeasurableSet.iInter fun s : Fin n.val → ℕ =>
    MeasurableSet.iInter fun a =>
      ((((first (.inl n)).inter (MeasurableSet.iInter fun j : Fin n.val => second j (s j))).inter
        (second n a)).inter (first (.inr ⟨n,s,a⟩)).compl).compl

theorem successTail_null (small : ∀ p, nullIdeal.Small (· ∈ {x | Predicts (code x) p}))
    {e : Query → ℕ} {y : Bits} (coh : Coherent e y) (k : ℕ) :
    law (Prod.mk y ⁻¹' successTail code e k) = 0 := by
  classical
  have chooseDigit (n : ℕ) (s : Fin n → ℕ) :
      ∃ a, ∀ b, y (e (.inr ⟨n,s,b⟩)) = true → a = b := by
    by_cases h : ∃ a, y (e (.inr ⟨n,s,a⟩)) = true
    · exact ⟨h.choose,fun b hb => coh.2 n s _ b h.choose_spec hb⟩
    exact ⟨0,fun b hb => False.elim (h ⟨b,hb⟩)⟩
  choose table ht using chooseDigit
  refine measure_mono_null ?_ (small (⟨_,coh.1⟩,table))
  intro x hx
  refine ⟨k,fun n hn act => ht n _ _ ?_⟩
  let s : Fin n → ℕ := fun i => code x i
  have avoid : (y,x) ∉ wrong code e n s (code x n) :=
    mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hx (⟨n,hn⟩ : Set.Ici k)) s) _
  exact Classical.byContradiction fun ne =>
    avoid ⟨⟨⟨act,mem_iInter.mpr fun _ => rfl⟩,rfl⟩,ne⟩

end Random.Product


end InfinitaryCombinatorics.Forcing
