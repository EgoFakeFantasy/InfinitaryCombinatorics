import LaverFusion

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

variable {N : M.Domain}

/-- The condition below the chosen front node meets the barrier on
some further cone. The club supplies its dense label inside N. -/
theoremₛ compatible_label (hw : M.IsOmega ω) (pos : order) (m : aux)
    (ready : Ready pairs ω S A T N) (hr : M.mem r A) (tr : M.mem t r)
    (pn : M.mem p N) (dn : M.mem D N) (hit : Barrier_d M S A D p)
    (inside : ∀ x, M.mem x r → M.MemberSubset t x → M.mem x p) :
    ∃ d, M.mem d D ∧ M.mem d N ∧ Cmp_d M A T A r d := by
  have mr := forget Z hw pos m hr
  have tree := (m.2.1 r).mp mr
  obtain_dep ⟨Y,ty,law⟩ := descendants Z (tall Z hw m mr) tr
  obtain_dep ⟨v,hv,cover⟩ := hit Y
    (fun y hy => inside y ((law y).mp hy).1 ((law y).mp hy).2) ty
  obtain ⟨vr,tv⟩ := (law v).mp hv
  obtain_dep ⟨d,dn',hd,dd,inc⟩ := ready.witness v p D (tree.1.1 v vr) pn dn cover
  obtain_dep ⟨s,hs,vs,split⟩ := tree.2.2 v vr
  obtain_dep ⟨q,hq,_,cut⟩ := restrict Z hw pos m hr hs split
  have qr : M.MemberSubset q r := fun y hy => ((cut y).mp hy).1
  have sd := inc s (inside s hs (go tv vs)) vs
  refine ⟨d,dd,dn',q,⟨hq,fun eq => KP.mem_irrefl_d kp A (eq ▸ hq),
    (pos.2.2.2 q r).mpr ⟨hq,hr,qr⟩⟩,(pos.2.2.2 q d).mpr ⟨hq,hd,?_⟩⟩
  intro x hx
  rcases ((cut x).mp hx).2 with xs | sx
  · exact (trees Z pos hd).2.1.2 s sd x (tree.1.1 x (qr x hx)) xs
  exact inc x (inside x (qr x hx) (go tv (go vs sx))) (go vs sx)

theoremₛ master (hw : M.IsOmega ω) (pos : order) (m : aux)
    (count : M.CardinalLessOrEqual pairs N ω) (ready : Ready pairs ω S A T N)
    (hp : M.mem p A) (pn : M.mem p N) :
    ∃ q, Below_d M A T A q p ∧ Mstr_d M A T A N q := by
  obtain_dep ⟨J,inj⟩ := count
  obtain_dep ⟨o,X,H,seq',next⟩ := run Z hw pos m ready inj hp pn
  obtain_dep ⟨q,f,hq,qp⟩ := fusion Z hw pos m seq' next
  have nz : q ≠ A := fun eq => KP.mem_irrefl_d kp A (eq ▸ hq)
  refine ⟨q,⟨hq,nz,(pos.2.2.2 q p).mpr ⟨hq,hp,qp⟩⟩,hq,nz,?_⟩
  intro D dn dense r hr
  obtain_dep ⟨i,hi,di⟩ := inj.1.2.2 D dn
  obtain_dep ⟨j,ij,hj⟩ := hw.1.2 i hi
  obtain_dep ⟨L,_,il⟩ := seq'.seq.2.2 i hi
  have rq := ((pos.2.2.2 r q).mp hr.2.2).2.2
  obtain_dep ⟨K,t,P,jk,tp,tr⟩ := meets Z hw m seq' f (forget Z hw pos m hr.1) rq j hj
  have hit := (next i j L K ij il jk t P tp).2 D ⟨di,dense⟩
  exact compatible_label Z hw pos m ready hr.1 tr ((seq'.valid j K jk).1 t P tp).2.1 dn hit
    (fun x hx tx => above Z hw m seq' f jk tp (rq x hx) tx)

theoremₛ proper (hw : M.IsOmega ω) (pos : order) : Proper_d pairs ω A T A := by
  obtain_dep ⟨B,R,m⟩ := auxiliary Z hw pos
  intro X inc
  obtain_dep ⟨C,hc,closed⟩ := club Z hw pos inc
  exact ⟨C,hc,fun N hn p pn hp _ => master Z hw pos m (hc.members N hn).2 (closed N hn) hp pn⟩

theoremₛ presentation : Definable.Presentation.{u} formula := by
  refine ⟨TreeFactor.description test full,?_⟩
  intro G z η sat
  obtain_dep ⟨w,hw,pos⟩ := (TreeFactor.formula_iff z test η).mp sat
  obtain ⟨ord,top⟩ := ordered.valid G z η sat
  exact ⟨ord,top,w,hw,proper z hw pos⟩

theoremₛ proper_iteration {γ} (hw : M.IsOmega ω) (ord : M.IsOrdinal γ) :
    ∃ δ b F K D V, M.SuccessorOf δ γ ∧
      Row_iteration_d pairs true ω b (successor (Definable.nameSchema formula))
        (Definable.nilEnv ω) δ F K ∧ Entry_d M γ D F ∧ Entry_d M γ V K ∧
      ∀ i C L, Entry_d M i C F → Entry_d M i L K → Proper_d pairs ω C L C := by
  obtain_dep ⟨δ,b,F,K,D,V,next,it,hd,hv⟩ := Definable.build Z formula ordered hw ord
  obtain ⟨rule,pr⟩ := rules Z hw (Definable.factor Z formula presentation.projections (Definable.nilEnv ω))
  exact ⟨δ,b,F,K,D,V,next,it,hd,hv,row_iteration_proper_l Z hw rule pr it⟩

end Laver
end InfinitaryCombinatorics.CountableSupport
