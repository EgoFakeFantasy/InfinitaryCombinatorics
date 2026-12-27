import Formalizations.CHBracket.HistoryBlock

/-!
# Fusing a family of ground mixtures before a move

Every earlier block is read on the same ground chart. At a common
refinement the read piece is forced to be the given one. The
pointwise limit therefore compares correctly with every earlier
piece, including those visible only on a subcondition.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {Γ : Type} [LinearOrder Γ] {D : Λ → Type} [∀ i, Inhabited (D i)]
  {E : Γ → Type} [∀ i, Inhabited (E i)] {s t u : WithTop Γ}

open Schedule Plan
variable {goal η : OmegaOne}

namespace HistoryBlock
open Family
variable {a : Full D}

variable {p q r : Family D E ⊤} {H : Past η (Mix a E)}

def Within (R : Restriction E) (r : Family D E ⊤) := ∀ x, R.Holds (r.tail x)

theorem Within.rebase {R : Restriction E} (h : Within R r) {b : Full D} (l : b ≤ r.base) :
    Within R (r.rebase l) := fun x => h (pull l x)

def EarlierWithin (R : Restriction E) (H : Past η (Mix a E)) :=
  ∀ j, ∀ t ∈ (H j).parts, Within R t

theorem fuse [WellFoundedLT Λ] [OrderBot Λ] [WellFoundedLT Γ] [Nonempty (Iio η)]
    (le : η ≤ goal) (h : Legal goal H) {b : Full D} (ba : b ≤ a) :
    ∃ r : Family D E ⊤, r.base ≤ b ∧ (∀ R, EarlierWithin R H → Within R r) ∧
      StageOK goal H r False := by
  have : Countable (Iio η) := (pred_countable η).to_subtype
  obtain ⟨c,cb,w⟩ := read_blocks H ba
  obtain ⟨r,l,d,u⟩ := run_fusion c le (fun i => (w i).varying) (h.run w)
  have ctl (R) (t : EarlierWithin R H) : Within R r :=
    d R (fun x j => t j _ ((w j).mem x) ((w j).arg x))
  refine ⟨r,l.trans cb,ctl,fun j t ht d k e x => ?_,?_⟩
  · have y := pull_comp e l x
    have same := (w j).fibre_eq ht (e.trans l) k x
    rw [y] at same
    have a := u (pull e x) (t.tail (pull k x)) (∅,0) ((eventually_ge_atTop j).mono
      fun i ji => Plan.pure_empty (((h.run w _).desc ji).trans_eq same) 0)
    exact a.sub
  intro i j ij m rk prot _ t ht s hs d k f e x
  have y := pull_comp e l x
  have same := (w j).fibre_eq hs (e.trans l) f x
  have early := (w i).fibre_eq ht (e.trans l) k x
  rw [y] at same early
  apply u
  filter_upwards [eventually_ge_atTop j] with z jz
  have bnd := (h.run w (pull l (pull e x))).keep i j z ij jz m rk (prot.to_stage z)
  rw [same,early,listing_same (t.supp _ default)] at bnd
  exact bnd

def Guarded (goal : OmegaOne) (H : Past η (Mix a E)) (q : Family D E ⊤)
    (g : Guard Γ) : Prop :=
  g.2 = Schedule.rank goal η ∧ ∀ i : Iio η, Schedule.rank goal i.val ≤ g.2 →
    ∀ t ∈ (H i).parts, Compatible q.base t.base → (t.tail default).listing g.2 ⊆ g.1

theorem provide_guard (le : η ≤ goal) (H : Past η (Mix a E))
    (u : q.base ≤ a) :
    ∃ d, ∃ l : d ≤ q.base, ∃ g : Guard Γ, (∀ R, EarlierWithin R H → ∀ i ∈ g.1, i ∈ R.support) ∧
      Guarded goal H (q.rebase l) g := by
  obtain ⟨d,l,h⟩ := Block.finite_cover H (stages goal η) q.base u
  let m := Schedule.rank goal η
  let s := stages goal η
  choose t mem sub using fun i : s => h i i.property
  let g := s.attach.biUnion fun i => ((t i).tail default).listing m
  have bound (R) (ok : EarlierWithin R H) : ∀ j ∈ g, j ∈ R.support := by
    intro j e
    obtain ⟨i,_,a⟩ := Finset.mem_biUnion.mp e
    exact (ok _ _ (mem i) default).subset (((t i).tail default).in_list.mp a).choose
  refine ⟨d,l,(g,m),bound,rfl,fun i hi p hp k => ?_⟩
  let v : s := ⟨i,stages_mem ((mem_Iio.mp i.property).trans_le le) hi⟩
  obtain ⟨b,bd,bp⟩ := k
  have eq : p = t v := (H i).unique _ hp _ (mem v) ⟨b,bp,bd.trans (sub v)⟩
  rw [eq]
  exact fun _ e => Finset.mem_biUnion.mpr ⟨v,Finset.mem_attach _ _,e⟩

theorem StageOK.advance {g : Guard Γ} (u : StageOK goal H q False)
    (guard : Guarded goal H q g) (l : Family.Pure g q r) : StageOK goal H r True := by
  refine ⟨fun i => (u.before i).down l.sub,?_⟩
  intro i j ij m rk prot top t ht s hs d dt ds dr x
  have k : m ≤ g.2 := (top trivial).trans_eq guard.1.symm
  have dq := dr.trans (base_mono l.sub)
  have keep := u.preserve i j ij m rk prot False.elim t ht s hs d dt ds dq x
  rw [pull_comp dr (base_mono l.sub)] at keep
  exact keep.trans ((l.tail _).reduce (((t.tail default).lists k).trans
    (guard.2 i (rk.trans k) _ ht ⟨d,dq,dt⟩)) k)

end HistoryBlock

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
