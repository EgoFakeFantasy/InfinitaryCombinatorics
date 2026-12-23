import Formalizations.UniversalNull.CoverCoding

/-! No matrix can list the larger set from the smaller one. One
strengthening reduces each row to countably many possibilities. This
uses simultaneous refinement only for the set of rows. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

open Cardinal
variable {I : Type u} {s : CutLaw} {Ω : Type u} [LinearOrder Ω]
variable {p q : Prep s Ω} {v : p.Q} {B : Completion (Joint s Ω)}

def NoListing (M : Type*) [CompleteBooleanAlgebra M] (J K : Type*) :=
  ∀ (F : J → K → M) (b : M), (∀ k, b ≤ ⨆ j, F j k) →
    (∀ j k l, k ≠ l → b ⊓ F j k ⊓ F j l = ⊥) → b = ⊥

variable {J K : Type u}

theorem no_listing [WellFoundedLT Ω] [Nonempty Ω] [NoMaxOrder Ω] (s : CutLaw) (room : Room Ω) (a : #J ≤ 𝔠) (b : 𝔠 < #K) :
    NoListing (Completion (Joint s Ω)) J K := by
  intro F B all one
  by_contra pos
  obtain ⟨p,v,n,d⟩ := Prep.read_positive room pos
  obtain ⟨q,h,k⟩ := Prep.meet a room (fun j => Prep.short_join room (F j)) p
  choose r l T m w using k
  have u : #(⋃ j, T j) ≤ 𝔠 := small_iUnion a fun j =>
    (mk_le_aleph0_iff.mpr (m j).to_subtype).trans aleph0_le_continuum
  have diff : ¬ (⋃ j, T j) = Set.univ := fun e =>
    b.not_ge (by rw [e,mk_univ] at u; exact u)
  obtain ⟨t,out⟩ := (show ∃ t, t ∉ ⋃ j, T j from by
    by_contra! g
    exact diff (eq_univ_of_forall g))
  let z := q.cell ((Prep.up h).map v)
  have nz : z ≠ ⊥ := fun e => (Prep.up h).pos_map n (Prep.cell_zero.mp e)
  have bz : z ≤ B := (d.up h).recover
  obtain ⟨j,y⟩ := compatible_piece nz (bz.trans (all t))
  have piece : z ⊓ F j t ≤ ⨆ i : T j, F j i.val := by
    apply le_trans _ (w j)
    exact le_inf (inf_le_left.trans ((q.cell_zone _).trans (Prep.zone_mono (l j))))
      (inf_le_right.trans (le_iSup (F j) t))
  obtain ⟨i,r⟩ := compatible_piece y piece
  have ne : t ≠ i.val := fun e => out (mem_iUnion.mpr ⟨j,e.symm ▸ i.property⟩)
  exact r (bot_unique ((inf_le_inf_right _ (inf_le_inf_right _ bz)).trans_eq
    (one j t i.val ne)))

theorem NoListing.rename {M : Type*} {N : Type*} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra N]
    (h : NoListing M J K) (e : M ≃o N) : NoListing N J K := by
  intro F b m n
  apply e.symm.injective
  rw [BotHomClass.map_bot]
  refine h (fun j k => e.symm (F j k)) _ (fun k => ?_) (fun j k i d => ?_)
  · simpa only [e.symm.map_iSup] using e.symm.monotone (m k)
  simpa only [InfHomClass.map_inf,BotHomClass.map_bot] using congrArg e.symm (n j k i d)

theorem set_no_listing : NoListing SetAlgebra (Set ℕ) CoverIndex :=
  (no_listing fairLaw (room_of_cof (small_wide fairLaw).large) mk_set_nat.le
    (show 𝔠 < #CoverIndex by rw [cover_size]; exact (smallBound_big fairLaw).trans_lt (Cardinal.cantor _))).rename (codedCompletion fairLaw SetOrder)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
