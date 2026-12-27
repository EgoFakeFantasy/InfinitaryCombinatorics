import Formalizations.CHBracket.MeasuredCollapse

/-!
# Recovering the truth of atomic formulas after the collapse

If two images agree, any pointwise difference gives equal images
strictly lower on the first side. This only requires induction on
one representative, even for the reverse inclusion.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Cardinal Filter
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
namespace Reflection
variable {κ : Cardinal.{0}} {m : MeasureAt κ} {n : ℕ}
namespace Samples
variable (S : Samples m)

theorem replace_left {a b c : S.tgt} (h : a.val =ᶠ[m.U] b.val) :
    S.pred a c ↔ S.pred b c :=
  eventually_congr (h.mono fun _ e => by rw [e])

theorem identify (a b : S.tgt) (e : S.collapse a = S.collapse b) : a.val =ᶠ[m.U] b.val := by
  induction a using S.wf.induction generalizing b with
  | h a ih =>
    have s : ∀ᶠ i in m.U, (a.val i).val ⊆ (b.val i).val := by
      rcases m.dichotomy (fun i => (a.val i).val ⊆ (b.val i).val) with l|l
      · exact l
      obtain ⟨u,v⟩ := S.separates l
      have w := S.below_image u
      rw [e] at w
      obtain ⟨c,hc,t⟩ := (S.predecessor _ _).mp w
      exact (v ((S.replace_left (ih _ u c t.symm)).mpr hc)).elim
    have t : ∀ᶠ i in m.U, (b.val i).val ⊆ (a.val i).val := by
      rcases m.dichotomy (fun i => (b.val i).val ⊆ (a.val i).val) with l|l
      · exact l
      obtain ⟨u,v⟩ := S.separates l
      have w := S.below_image u
      rw [← e] at w
      obtain ⟨c,hc,t⟩ := (S.predecessor _ _).mp w
      exact (v ((S.replace_left (ih _ hc _ t)).mp hc)).elim
    exact (s.and t).mono fun _ p => Subtype.ext (ZFSet.ext fun _ => ⟨fun h => p.1 h,fun h => p.2 h⟩)

theorem collapse_mem (a b : S.tgt) : S.collapse a ∈ S.collapse b ↔ S.pred a b := by
  refine ⟨fun h => ?_,S.below_image⟩
  obtain ⟨c,hc,t⟩ := (S.predecessor _ _).mp h
  exact (S.replace_left (S.identify _ _ t)).mp hc

def target : Realization m where
  T := S.tgt
  size := S.smallTgt
  inh := ⟨⟨_,S.diagonal⟩⟩
  val := S.collapse
  closed a z h := by
    obtain ⟨b,_,t⟩ := (S.predecessor _ _).mp h
    exact ⟨b,t⟩
  run a := a.val
  mem := S.collapse_mem
  sep a b := ⟨S.separate a b,rfl⟩
  skolem φ b f := ⟨⟨_,S.tgtClosed.all φ (fun i => (b i).val) (fun i => (f i).val)
    (fun i => (b i).property) (fun i => (f i).property)⟩,rfl⟩

end Samples
end Reflection

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
