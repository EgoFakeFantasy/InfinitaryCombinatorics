import LaverPalette
import LaverFusion

/-! Fusion for any internally countable family of pure barrier tasks. -/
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

variable {N U G : M.Domain}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate PavedStep_d / pavedStep_m (ω S A B R o J i L K) in M using I :=
  ⟪Miller.advance_sat_l(ω,B,R,o,i,L,K) ∧
    ∀ v Q, entry_sat_l(v,Q,K) → Miller.branchAt_sat_l(ω,L,v) ∧
      ∀ D, entry_sat_l(D,i,J) → paved_sat_l(S,A,D,Q)⟫

theoremₛ paved_step (hw : M.IsOmega ω) (pos : order) (m : aux)
    (law : ∀ q, M.mem q C ↔ M.mem q A ∧ Paved_d M S A N q)
    (inh : M.mem U G) (tasks : ∀ D, M.mem D G → Solves pairs ω S A N D)
    (inj : M.IsSetInjectionFromTo pairs J G ω)
    (empty : ∀ x, ¬ M.mem x o)
    (prod : M.IsCartesianProduct pairs W S A) (i : M.Domain)
    (sub : M.MemberSubset L W) (front : Front_d pairs ω B C L) :
    ∃ K, M.MemberSubset K W ∧ Front_d pairs ω B C K ∧
      PavedStep_d pairs ω S A B R o J i L K := by
  obtainₛ Y,cut := ⟪y ∈ W | ∃ v Q, kpair_sat_l(y,v,Q) ∧ Miller.branchAt_sat_l(ω,L,v) ∧
    ∀ D, entry_sat_l(D,i,J) → paved_sat_l(S,A,D,Q)⟫ using pairs
  apply step_by Z hw pos m empty prod i sub front
    (fun Q => ∀ D, Entry_d M D i J → Paved_d M S A D Q) cut
  intro p hp pc v hv sv
  obtain_dep ⟨D,dg,unique⟩ : ∃ D, M.mem D G ∧ ∀ E, Entry_d M E i J → D = E := by
    by_cases some : ∃ D, Entry_d M D i J
    · obtain_dep ⟨D,di⟩ := some
      exact ⟨D,inj.1.input_mem_of_pairMember di,fun E ei => inj.2 D E i di ei⟩
    exact ⟨U,inh,fun E ei => (some ⟨E,ei⟩).elim⟩
  obtain ⟨inc,solve⟩ := tasks D dg
  obtain_dep ⟨q,hq,qp,stem,hit⟩ := pave_again Z hw pos m hp ((law p).mp pc).2 hv sv solve
  exact ⟨q,hq,(law q).mpr ⟨hq,paved_mono inc hit⟩,qp,stem,fun E ei => unique E ei ▸ hit⟩

/-- Fuse all tasks in one internal sequence. Only the first label
is required to lie in N, later labels carry exact cone agreement. -/
theoremₛ paved_fusion (hw : M.IsOmega ω) (pos : order) (m : aux)
    (hp : M.mem p A) (pn : M.mem p N)
    (inh : M.mem U G) (tasks : ∀ D, M.mem D G → Solves pairs ω S A N D)
    (count : M.CardinalLessOrEqual pairs G ω) :
    ∃ q, M.mem q A ∧ M.MemberSubset q p ∧
      ∀ D, M.mem D G → ∀ r, M.mem r A → M.MemberSubset r q →
        ∃ d, M.mem d A ∧ M.mem d D ∧ ∃ s, M.mem s A ∧ M.MemberSubset s r ∧ M.MemberSubset s d := by
  obtain_dep ⟨J,inj⟩ := count
  obtainₛ C,law := ⟪q ∈ A | paved_sat_l(S,A,N,q)⟫
  obtain_dep ⟨o,empty,_⟩ := hw.1.1
  obtain_dep ⟨_,tree,t,stem⟩ := trees Z pos hp
  obtainₛ W,prod := ⟪S × A⟫ using pairs
  obtain_dep ⟨d,pair⟩ := (pairs).total t p
  have root : Entry_d M t p W := ⟨d,pair,(prod d).mpr ⟨t,tree.1 t stem.1,p,hp,pair⟩⟩
  let ρ := (((((((Definable.nilEnv p).push ω).push S).push A).push B).push R).push o).push J
  let φ : UnarySchema (7+2) := {
    code := closedₛ pavedStep_m (.bound 9) (.bound 8) (.bound 7) (.bound 6)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read i L K : φ.denote ((ρ.push i).push L) K ↔ PavedStep_d pairs ω S A B R o J i L K :=
    readₛ pavedStep_sat_l pairs Z.1 (((ρ.push i).push L).push K)
      (.bound 9) (.bound 8) (.bound 7) (.bound 6)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨X,H,seq,all⟩ := run_with_steps Z φ ρ _ read (fun _ _ _ h => h.1) hw
    root stem.1 (stem.2.2 t stem.1 (fun _ h => h)) (forget Z hw pos m hp)
    ((law p).mpr ⟨hp,paved_self hp pn⟩)
    (fun i _ _ sub fr => paved_step Z hw pos m law inh tasks inj empty prod i sub fr)
  obtain_dep ⟨q,f,hq,qp⟩ := fusion_branches Z hw pos m seq
    (fun i j L K ij il jk v Q e => ((all i j L K ij il jk).2 v Q e).1)
  refine ⟨q,hq,qp,?_⟩
  intro D dg r hr rq
  obtain_dep ⟨i,hi,di⟩ := inj.1.2.2 D dg
  obtain_dep ⟨j,ij,hj⟩ := hw.1.2 i hi
  obtain_dep ⟨L,_,il⟩ := seq.seq.2.2 i hi
  have mr := forget Z hw pos m hr
  obtain_dep ⟨K,v,Q,jk,vq,vr⟩ := meets Z hw m seq f mr rq j hj
  have pave := ((all i j L K ij il jk).2 v Q vq).2 D di
  obtain_dep ⟨Y,ty,cut⟩ := descendants Z (tall Z hw m mr) vr
  have inside x (hx : M.mem x r) (vx : M.MemberSubset v x) :=
    above Z hw m seq f jk vq (rq x hx) vx
  obtain_dep ⟨z,hz,d,hd,dd,agree⟩ := pave Y
    (fun x hx => inside x ((cut x).mp hx).1 ((cut x).mp hx).2) ty
  obtain ⟨zr,vz⟩ := (cut z).mp hz
  exact ⟨d,hd,dd,cone_below Z hw pos m hr hd zr
    (fun x hx zx => (agree x zx).mp (inside x hx (go vz zx)))⟩

end Laver
end InfinitaryCombinatorics.CountableSupport
