import Formalizations.CHBracket.Depends

/-!
# Extending a collapse at an unused slot

The domain is a set of pairs of an iteration stage with a member of
ω₁. A fresh slot can be chosen simultaneously outside any specified
countable subset of ω₁.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {D : Λ → Type} [∀ i, Inhabited (D i)]
namespace Plan

variable (p : Full D) (i : Λ) (ν : OmegaOne) (a : D i)

def setPay (j : Λ) (μ : OmegaOne) (x : A Λ) : D j :=
  if h : j = i then if μ = ν then h.symm ▸ a else p.pay j μ x else p.pay j μ x

theorem unchanged (j μ) (l : (j,μ) ≠ (i,ν)) (x) :
    p.setPay i ν a j μ x = p.pay j μ x := by
  by_cases eq : j = i
  · subst j
    simp [setPay,show μ ≠ ν from fun e => l (Prod.ext rfl e)]
  simp [setPay,eq]

@[simp] theorem changed (x) : p.setPay i ν a i ν x = a := by simp [setPay]

def assign : Full D where
  supp := insert i p.supp
  small := p.small.insert _
  bounded _ _ := WithTop.coe_lt_top _
  f := p.f
  chart := p.chart
  fixed j h := p.fixed j fun k => h (.inr k)
  dom := insert (i,ν) p.dom
  count := p.count.insert _
  active b h := h.elim (fun e => e.symm ▸ mem_insert _ _) (fun k => .inr (p.active b k))
  pay := p.setPay i ν a
  unused j μ h x := by
    rw [unchanged _ _ _ _ _ _ (fun e => h (.inl e)),p.unused _ _ (fun k => h (.inr k))]
  early j μ x y h := by
    by_cases eq : (j,μ) = (i,ν)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      rw [changed,changed]
    rw [unchanged _ _ _ _ _ _ eq,unchanged _ _ _ _ _ _ eq,p.early _ _ _ _ h]
  flat j μ := by
    by_cases eq : (j,μ) = (i,ν)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact fun x => Eventually.of_forall fun _ => by rw [changed,changed]
    exact fun x => (p.flat j μ x).mono fun y h => by
      rw [unchanged _ _ _ _ _ _ eq,unchanged _ _ _ _ _ _ eq,h]

theorem assign_le (h : (i,ν) ∉ p.dom) : p.assign i ν a ≤ p := by
  refine ⟨subset_insert _ _,subset_insert _ _,fun x => ⟨x,rfl,fun j μ k => ?_⟩⟩
  exact (p.unchanged i ν a _ _ (fun eq => h (eq ▸ k)) _).symm

theorem fresh {S : Set OmegaOne} (ct : S.Countable) :
    ∃ ν ∉ S, (i,ν) ∉ p.dom := by
  by_contra! no
  have all : Set.univ ⊆ S ∪ Prod.snd '' p.dom := by
    intro ν _
    by_cases h : ν ∈ S
    · exact .inl h
    exact .inr ⟨(i,ν),no ν h,rfl⟩
  have l := le_aleph0_iff_set_countable.mpr ((ct.union (p.count.image Prod.snd)).mono all)
  rw [mk_univ,size_one] at l
  exact aleph0_lt_aleph_one.not_ge l

end Plan

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
