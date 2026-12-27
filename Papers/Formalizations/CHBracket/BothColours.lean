import Formalizations.CHBracket.CutCounts
import Formalizations.CHBracket.BinaryGraph

/-!
# Both colours occur on every uncountable set

An omitted colour forces all comparisons on increasing pairs to have
the same direction. The counting lemma applies to the whole set.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal

namespace Sierpinski
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

variable {w k c d P f a b R H : M.Domain}

theorem two (zf : M.Models ZF) (hw : M.IsOmega w) :
    ∃ d, M.mem d w ∧ ∃ a, M.mem a d ∧ ∃ b, M.mem b d ∧ a ≠ b ∧
      ∀ n, M.mem n d → n = a ∨ n = b := by
  obtain ⟨x,empty,hx⟩ := hw.1.1
  obtain ⟨y,s,hy⟩ := hw.1.2 x hx
  obtain ⟨z,t,hz⟩ := hw.1.2 y hy
  have ne : x ≠ y := fun e => KP.mem_irrefl_d (ZF.modelsKP zf) _ (e ▸ s.predecessor_mem)
  refine ⟨z,hz,x,(t x).mpr (.inl s.predecessor_mem),y,t.predecessor_mem,ne,?_⟩
  intro n hn
  rcases (t n).mp hn with l|l
  · rcases (s n).mp l with m|m
    · exact (empty _ m).elim
    exact .inl (zf.1.eq_of_same_members _ _ m)
  exact .inr (zf.1.eq_of_same_members _ _ l)

theorem hits (z : M.Models ZFC) (hw : M.IsOmega w) (hk : FirstUncountable_d I w k)
    (hc : M.IsOrdinal c) (hp : M.IsPowerSetOf P w)
    (hf : M.IsSetInjectionFromTo I f c P)
    (two : ∀ n, M.mem n d → n = a ∨ n = b)
    (read : ∀ x, M.mem x c → ∀ y, M.mem y c → ∀ n, M.mem n d →
      (Edge_d I R x y n ↔ Label_d I w f x y a b n))
    (hs : M.MemberSubset H c) (eq : M.Equinumerous I k H)
    (n) (hn : M.mem n d) : Hit_d I R H n := by
  have zf := ZFC.models_zf_l z
  by_contra absent
  have miss x (hx : M.mem x H) y (hy : M.mem y H) (xy : M.mem x y) :
      ¬ Label_d I w f x y a b n := by
    intro t
    have ne : x ≠ y := fun e => KP.mem_irrefl_d (ZF.modelsKP zf) _ (e ▸ xy)
    exact absent ⟨x,hx,y,hy,ne,(read _ (hs _ hx) _ (hs _ hy) n hn).mpr t⟩
  obtain ⟨g,hg⟩ := eq
  refine hk.2.1 (ErdosRado.compose I zf ⟨g,hg.1⟩
    (countable I z hw hc hp hf hs ?_))
  intro x hx y hy t ht xy yt
  rw [← forward I zf hc (hs _ hy) xy,← forward I zf hc (hs _ ht) yt]
  rcases two _ hn with l|l
  · exact iff_of_false (fun r => miss _ hx _ hy xy (.inl ⟨r,l⟩))
      (fun r => miss _ hy _ ht yt (.inl ⟨r,l⟩))
  exact iff_of_true (by_contra fun r => miss _ hx _ hy xy (.inr ⟨r,l⟩))
    (by_contra fun r => miss _ hy _ ht yt (.inr ⟨r,l⟩))

end Sierpinski

end InfinitaryCombinatorics.Formalizations.CHBracket.Object
