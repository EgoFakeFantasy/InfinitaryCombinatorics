import InfinitaryCombinatorics.PCF.PanelMarginalTest

/-!
# One colour at both coordinates, in any prescribed club
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
def CutSelfReturn (P : Point δ → Set (Ideal (Point δ))) (hd : δ.IsRegular) (hu : ℵ₀ < δ) : Prop :=
  ∃ K : Ideal (CutFiber P), K.IsUltrafilterDual ∧ (cutFiberIdeal P hd hu).Le K ∧
    K.pushforward CutFiber.site = K.fubini CutFiber.law

def CutColorEdge (P : Point δ → Set (Ideal (Point δ))) : Prop :=
  ∀ (L : Type u) [Fintype L] (c : Point δ → L) (D : Set (Point δ)), IsClub D →
    ∃ x : CutFiber P, x.site ∈ D ∧ x.law.Eventually (fun j => j ∈ D ∧ c j = c x.site)

theorem CutSelfReturn.edge (h : CutSelfReturn P hd hu) : CutColorEdge P := by
  classical
  obtain ⟨K,hK,hle,he⟩ := h
  intro L _ c D hD
  obtain ⟨t,_,ht⟩ := hK.exists_eventually_of_finset_cover
    (P := fun t x => c x.site = t) Finset.univ
    (K.eventually_of_forall fun _ => ⟨_,Finset.mem_univ _,rfl⟩)
  have hn : (K.pushforward CutFiber.site).Eventually (fun j => c j = t) := ht
  rw [he,Ideal.fubini_eventually_iff] at hn
  have hm : K.Eventually (fiberRegion P D) := hle _ ⟨D,hD,fun _ hx hh => hh hx⟩
  by_contra hno
  apply hK.1.not_eventually_of_forall_not _ (K.eventually_and hm (K.eventually_and ht hn))
  exact fun x hx => hno ⟨x,hx.1.1,x.law.eventually_mono
    (x.law.eventually_and hx.1.2 hx.2.2) fun _ hj => ⟨hj.1,hj.2.trans hx.2.1.symm⟩⟩

end InfinitaryCombinatorics.PCF
