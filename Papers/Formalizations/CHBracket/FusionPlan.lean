import Formalizations.CHBracket.FusionChart

/-!
# Combining the limiting Sacks chart with the collapse names

An assigned value is read at any stage where it has appeared, using
the unique address of the limiting output in that stage. The result
is independent of the stage.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
variable {D : Λ → Type} [∀ i, Inhabited (D i)] {s t u : WithTop Λ}

variable {ι : Type} [LinearOrder ι] [Nonempty ι]

namespace Sequence
open Plan
variable (E : Sequence ι D)

theorem address (j : ι) (x : A Λ) : ∃ y, (E.a j).f y = E.limit x := by
  have e : ∀ᶠ l in atTop, Pure (∅,0) (E.a j) (E.a l) :=
    (eventually_ge_atTop j).mono fun _ h => pure_empty (E.desc h) _
  obtain ⟨y,h,_⟩ := E.mem x _ _ e
  exact ⟨y,h⟩

def addr (j : ι) (x : A Λ) := (E.address j x).choose

theorem addr_eq (j : ι) (x : A Λ) : (E.a j).f (E.addr j x) = E.limit x :=
  (E.address j x).choose_spec

theorem fixed (i : Λ) (hi : i ∉ ⋃ j, (E.a j).supp) (x : A Λ) : E.limit x i = x i := by
  have none (j) : i ∉ (E.a j).supp := fun e => hi (mem_iUnion.mpr ⟨j,e⟩)
  let j := Classical.arbitrary ι
  funext n
  have late : ∀ᶠ l in atTop, Pure ({i},n+1) (E.a j) (E.a l) := by
    refine (eventually_ge_atTop j).mono fun l h => ⟨E.desc h,fun y k hk => ?_⟩
    have eq : k = i := Finset.mem_singleton.mp hk
    subst k
    rw [pull_fixed _ (none _)]
  obtain ⟨z,eq,hz⟩ := E.read_at (E.mem x) _ _ late
  rw [← eq,(E.a j).fixed _ (none j)]
  exact (hz n (Nat.lt_succ_self n)).symm

def payment (i : Λ) (ν : OmegaOne) : A Λ → D i :=
  if e : ∃ j, (i,ν) ∈ (E.a j).dom then (E.a e.choose).pay i ν ∘ E.addr e.choose
  else fun _ => default

theorem pay_step {j l : ι} (le : j ≤ l) {i : Λ} {ν : OmegaOne} (e : (i,ν) ∈ (E.a j).dom)
    (x : A Λ) : (E.a j).pay i ν (E.addr j x) = (E.a l).pay i ν (E.addr l x) := by
  have eq : E.addr j x = pull (E.desc le) (E.addr l x) := (E.a j).chart.inj (by
    rw [addr_eq,apply_pull,addr_eq])
  rw [eq,pay_pull _ _ _ _ e]

theorem pay_eq {j : ι} {i : Λ} {ν : OmegaOne} (e : (i,ν) ∈ (E.a j).dom) (x : A Λ) :
    (E.a j).pay i ν (E.addr j x) = E.payment i ν x := by
  have ex : ∃ l, (i,ν) ∈ (E.a l).dom := ⟨j,e⟩
  simp only [payment,dite_eq_left ex,Function.comp_apply]
  rcases le_total j ex.choose with le|le
  · exact E.pay_step le e x
  exact (E.pay_step le ex.choose_spec x).symm

variable [WellFoundedLT Λ]

theorem tri_addr (j : ι) : Tri (E.addr j) :=
  (E.a j).chart.toTri.factor E.chart.toTri (E.addr_eq j)

variable [Countable ι]

def fusion : Full D where
  supp := ⋃ j, (E.a j).supp
  small := countable_iUnion fun j => (E.a j).small
  bounded _ _ := WithTop.coe_lt_top _
  f := E.limit
  chart := E.chart
  fixed := E.fixed
  dom := ⋃ j, (E.a j).dom
  count := countable_iUnion fun j => (E.a j).count
  active a e := by
    obtain ⟨j,hj⟩ := mem_iUnion.mp e
    exact mem_iUnion.mpr ⟨j,(E.a j).active _ hj⟩
  pay := E.payment
  unused i ν e x := by
    have no : ¬ ∃ j, (i,ν) ∈ (E.a j).dom := fun h => e (mem_iUnion.mpr h)
    simp [payment,no]
  early i ν x y e := by
    unfold payment
    split
    · exact (E.a _).early _ _ _ _ ((E.tri_addr _).atCut.mpr e)
    rfl
  flat i ν := by
    unfold payment
    split
    · exact ((E.a _).flat i ν).comp (E.tri_addr _).cont
    exact flat_const _

theorem fusion_le (j : ι) : E.fusion ≤ E.a j :=
  ⟨subset_iUnion (fun l => (E.a l).supp) j,subset_iUnion (fun l => (E.a l).dom) j,
    fun x => ⟨E.addr j x,E.addr_eq j x,fun _ _ h => E.pay_eq h x⟩⟩

theorem retain {p : Full D} {g : Guard Λ} (e : ∀ᶠ j in atTop, Pure g p (E.a j)) :
    Pure g p E.fusion := by
  obtain ⟨j,hj⟩ := e.exists
  have l := (E.fusion_le j).trans hj.sub
  refine ⟨l,fun x i hi => ?_⟩
  obtain ⟨z,eq,hz⟩ := E.mem x p g e
  have iden : pull l x = z := p.chart.inj ((apply_pull l x).trans eq.symm)
  rw [iden]
  exact hz _ hi

end Sequence

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
