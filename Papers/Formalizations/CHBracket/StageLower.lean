import Formalizations.CHBracket.StageVisit

/-!
# A dense root comparison with each earlier label

At time n+1 the chosen local representative is strictly later than n.
It can be used to compare a global bound to any label at time n.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

namespace Cuts
variable {w κ : S.Domain}
variable {J i j p q a b c x y : S.Domain}
open Blend
variable {k B R L F D V X Y r s t u v z a' b' p' q' u' x' y' : S.Domain}
variable {M N O E H G A T W U Z₀ m n e f g h₀ l i' j' m' n' s' t' r' v' z' : S.Domain}
open Palette
open Grading
variable {π : Filtration S} {P : Run S π.k} {Δ : Grading π P F E M N}
variable {α β γ δ θ η Y₀ X₀ K H₀ Q₀ D₀ V₀ L₀ U₀ G₀ J₀ n₀ p₀ q₀ r₀ i₀ j₀ : S.Domain}
variable {C P₀ P₁ D₁ T₁ H₁ L₁ H₂ V₁ Y₁ F₁ Z₁ c₀ d₀ a₀ b₀ x₀ y₀ t₀ u₀ l₀ : S.Domain}
namespace ReadingRows
variable {g₀ : Grades π w}

set_predicate Lower_d / stageLower_m (k w B R L α F r) in S :=
  ⟪∀ x ∈ B, rebaseRows_sat_l(k,B,R,L,α,r,x) → ∀ a ∈ B, restrict_sat_l(k,B,R,L,α,x,a) →
    ∀ n ∈ w, ∀ p ∈ B, stageLabel_sat_l(k,B,R,L,α,F,n,p,a) →
      ∃ y ∈ B, rebaseRows_sat_l(k,B,R,L,α,x,y) ∧ rd_entry0_sat_l(y,p,R)⟫

abbrev Lower (π : Filtration S) (w α F r) := Lower_d (S := S) π.k w π.B π.R π.L α F r

namespace Readout
variable (v₀ : Readout g₀ α F d₀)
include v₀

theorem compare (hr : π.Has r) (hq : π.Has q) (rq : π.Le r q)
    (t : Complete g₀ α F d₀ j A q) (o : Over π α r a x)
    (hn : S.mem n w) (hj : S.mem j w) (nj : S.mem n j) (l : Label π α F n p a) :
    ∃ y, π.Has y ∧ π.Rebase α x y ∧ π.Le y p := by
  have v : π.Valid α := .inr v₀.ak
  obtain ⟨u,qu⟩ := π.cut v hq
  have hx := (π.rebase_le o.1).1
  have xq := π.trans hx hr hq (π.rebase_le o.1).2 rq
  obtain ⟨z,qz,za⟩ := π.rebase_to v hq qu o.2.1 (π.mono hx hq xq o.2 qu)
  obtain ⟨s,hs,⟨b,_,db,k,hk,kj,p',_,lp,g,_⟩,zs⟩ := t _ (π.rebase_le qz).1 qz
  have ab : Subroot π α a b :=
    ⟨db.1,π.mono hs zs.1 (π.rebase_le zs).2 g.2 za⟩
  have ow := v₀.hw.isOrdinal (ZF.modelsKP (ZFC.models_zf_l π.z))
  have nk : S.mem n k := by
    rcases ow.compare_eq_l π.z.1 hj hk with rfl|m|m
    · exact nj
    · exact (ow.mem hk).transitive _ m _ nj
    exact (kj m).elim
  obtain ⟨c,_,bc,t',ht',o',t'p⟩ := v₀.descend _ db _ _ _ _ hn hk nk (label_down π l ab) lp
  have st' := over_weaker π g o' bc.2
  obtain ⟨y,d,yc⟩ := π.rebase_to v hx o.2 bc.1 (sub_trans π o.2.1 ab bc).2
  have qst := π.rebase_trans (π.rebase_trans qz zs) st'.1
  have hy := (π.rebase_le d).1
  have yq := π.trans hy hx hq (π.rebase_le d).2 xq
  have yt := π.rebase_mono qst hy yq yc o'.2 (π.refl bc.1.1)
  exact ⟨y,hy,d,π.trans hy ht' l.2.1 yt t'p⟩

theorem bound (iv : g₀.Intervals) (comb : π.Combines) (counted : π.Counted w)
    (fusion : g₀.Fusion) (hc : g₀.Budget C) (hp : π.Has p)
    (start : ∀ i, S.mem i w → (∀ z, ¬ S.mem z i) → Realize g₀ α F d₀ i C p) :
    ∃ r, g₀.Save C p r ∧ Lower π w α F r := by
  obtain ⟨r,h,e⟩ := v₀.visit iv comb counted fusion hc hp start
  refine ⟨r,h,?_⟩
  intro x _ rx a _ xa n hn y _ v
  obtain ⟨j,s,hj⟩ := v₀.hw.1.2 _ hn
  obtain ⟨q,A,hq,t,rq⟩ := e _ hj
  exact v₀.compare h.2.1 hq rq t ⟨rx,xa⟩ hn hj s.predecessor_mem v

end Readout
end ReadingRows
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
