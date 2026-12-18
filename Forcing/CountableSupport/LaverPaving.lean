import LaverPure
import SplittingUpper

/-! Exact cone agreement for successive Laver refinements. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Laver
open YesMetaZFC.SetTheory.Descriptive Miller
variable {ω S A T B R p q r t s v u x D : M.Domain}
local_alias "order" => TreeFactor.TreeOrder_d (M := M) test ω A T S
local_alias "aux" => Miller.Poset_d pairs ω B R S
variable {X Y F J Q K L C W H E c a b i j k n l d f g h z y o P w : M.Domain}

variable {N : M.Domain}

variable (M : Structure.{u}) in
set_predicate Paved_d / paved_m (S A D p) in M :=
  ⟪∀ r, r ⊆ p → tallTree_sat_l(S,r) →
    ∃ v ∈ r, ∃ d ∈ A, d ∈ D ∧ ∀ y, v ⊆ y → (y ∈ p ↔ y ∈ d)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate CanPave_d / canPave_m (ω S A D p t) in M using I :=
  ⟪∃ q ∈ A, q ⊆ p ∧ trunk_sat_l(ω,q,t) ∧ paved_sat_l(S,A,D,q)⟫

theoremₛ paved_self (hp : M.mem p A) (hd : M.mem p D) : Paved_d M S A D p := by
  intro r _ tr
  obtain_dep ⟨v,hv⟩ := tr.1
  exact ⟨v,hv,p,hp,hd,fun _ _ => Iff.rfl⟩

theoremₛ paved_mono (sub : M.MemberSubset D N) (hit : Paved_d M S A D p) :
    Paved_d M S A N p := by
  intro r inc tr
  obtain_dep ⟨v,hv,d,hd,dd,agree⟩ := hit r inc tr
  exact ⟨v,hv,d,hd,sub d dd,agree⟩

theoremₛ pave_join (hw : M.IsOmega ω) (pos : order) (m : aux) (hp : M.mem p A)
    (ht : M.mem t p)
    (many : ∀ n, M.mem n ω → ∃ a, M.mem a ω ∧ M.mem n a ∧
      ∃ u, M.mem u p ∧ Fseq_end_d pairs ω u t a ∧ CanPave_d pairs ω S A D p u) :
    CanPave_d pairs ω S A D p t := by
  obtainₛ H,lawH := ⟪q ∈ A | paved_sat_l(S,A,D,q)⟫
  obtain_dep ⟨Q,hQ,sub,trunk,hit⟩ := weave Z hw pos m hp ht (D := H) (by
    intro n hn
    obtain_dep ⟨a,ha,na,u,hu,ext,q,hq,qp,stem,bar⟩ := many n hn
    exact ⟨a,ha,na,u,hu,ext,q,hq,qp,stem,(lawH q).mpr ⟨hq,bar⟩⟩)
  refine ⟨Q,hQ,sub,trunk,?_⟩
  intro r rq grow
  obtain_dep ⟨z,hz,q,qd,inc,inside⟩ := hit r rq grow
  obtain_dep ⟨L,tl,law⟩ := descendants Z grow hz
  obtain_dep ⟨v,hv,d,hd,dd,agree⟩ := ((lawH q).mp qd).2 L (fun y hy =>
    inside y (rq y ((law y).mp hy).1) ((law y).mp hy).2) tl
  obtain ⟨vr,zv⟩ := (law v).mp hv
  exact ⟨v,vr,d,hd,dd,fun y vy =>
    Iff.trans ⟨fun hy => inside y hy (go zv vy),inc y⟩ (agree y vy)⟩

/-- Above the last exceptional child none of the cones can be paved. -/
theoremₛ pave_cut (hw : M.IsOmega ω) (pos : order) (m : aux) (hp : M.mem p A)
    (ht : M.mem t p) (bad : ¬ CanPave_d pairs ω S A D p t) :
    ∃ n, M.mem n ω ∧ ∀ a, M.mem a ω → M.mem n a → ∀ u, M.mem u p →
      Fseq_end_d pairs ω u t a → ¬ CanPave_d pairs ω S A D p u := by
  apply Classical.byContradiction
  intro all
  apply bad
  apply pave_join Z hw pos m hp ht
  intro n hn
  apply Classical.byContradiction
  intro no
  exact all ⟨n,hn,fun a ha na u hu ext good => no ⟨a,ha,na,u,hu,ext,good⟩⟩

/-- A fusion label need not belong to N. Exact agreement farther
up each tall subtree lets us solve a new task using only N-labels. -/
theoremₛ pave_again (hw : M.IsOmega ω) (pos : order) (m : aux) (hp : M.mem p A)
    (old : Paved_d M S A N p) (ht : M.mem t p) (split : Miller.Split_d pairs ω p t)
    (solve : ∀ d, M.mem d A → M.mem d N → ∀ v, M.mem v d → Miller.Split_d pairs ω d v →
      CanPave_d pairs ω S A D d v) : CanPave_d pairs ω S A D p t := by
  apply Classical.byContradiction
  intro bad
  obtainₛ G,law := ⟪x ∈ p | ¬ canPave_sat_l(ω,S,A,D,p,x)⟫ using pairs
  obtain_dep ⟨r,hr,rp,stem,stay⟩ := prune Z hw pos m hp ht ((law t).mpr ⟨ht,bad⟩) (by
    intro x xp tx gx n hn
    obtain_dep ⟨i,hi,cut⟩ := pave_cut Z hw pos m hp xp ((law x).mp gx).2
    obtain_dep ⟨j,hj,nj,ij⟩ := above_two Z hw hn hi
    obtain_dep ⟨a,ha,ja,u,hu,ext⟩ := fork Z hw pos m hp split x xp tx j hj
    have lt := ((hw.isOrdinal kp).mem ha).transitive j ja
    exact ⟨a,ha,lt n nj,u,hu,ext,(law u).mpr ⟨hu,cut a ha (lt i ij) u hu ext⟩⟩)
  obtain_dep ⟨Y,tallY,cut⟩ := descendants Z (tall Z hw m (forget Z hw pos m hr)) stem.1
  obtain_dep ⟨v,hv,d,hd,dn,agree⟩ := old Y (fun x hx => rp x ((cut x).mp hx).1) tallY
  obtain ⟨vr,tv⟩ := (cut v).mp hv
  have vd := (agree v (fun _ h => h)).mp (rp v vr)
  obtain_dep ⟨q,hq,qd,tr,hit⟩ := solve d hd dn v vd (by
    intro n hn
    obtain_dep ⟨a,ha,na,u,hu,ext⟩ := stem.2.2 v vr tv n hn
    exact ⟨a,ha,na,u,(agree u (Fseq_end_d.subset_l pairs ext)).mp (rp u hu),ext⟩)
  refine ((law v).mp (stay v vr tv)).2 ⟨q,hq,?_,tr,hit⟩
  intro y hy
  rcases tr.2.1 y hy with yv | vy
  · exact (trees Z pos hp).2.1.2 v (rp v vr) y ((trees Z pos hq).2.1.1 y hy) yv
  exact (agree y vy).mpr (qd y hy)

end Laver
end InfinitaryCombinatorics.CountableSupport
