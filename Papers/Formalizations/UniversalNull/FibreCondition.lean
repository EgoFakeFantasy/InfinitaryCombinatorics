import Formalizations.UniversalNull.FibreTest
import Formalizations.UniversalNull.SampleTest

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
open RandomInput Forest
variable {Γ : M.Domain → Prop}
variable (sys : Fibres M B R B D S) (hd : M.mem d D)
    (rel : ∀ x y, ent x y V ↔ M.mem x d ∧ M.mem y d ∧ ent x y R)
local_alias "Mid" => extension_l M zf d V d Γ
open Prefix
variable (ord : Cond_order_d M d V d) (gmid : Generic_d M d V d Γ) (gp : Γ p)
    (ι : M.Domain → (Mid).Domain) (chk : ∀ x t, Check_d M p x t → Qval_d M d V d Γ t (ι x))
    (full : ∀ x y, (Mid).mem y (ι x) ↔ ∃ a, M.mem a x ∧ ι a = y) (inj : Function.Injective ι)
    (bk : Book_d M w P T) (sr : M.SuccessorOf r j) (flags : Flags pairs w T j W Γ)
    {Q' D' V' : (Mid).Domain} (py' : (Mid).IsPowerSetOf Q' (ι w))
local_alias "zm" => preserves_zfc_l ord Z gmid
local_alias "im" => image_member_l ι inj full

include hw py gp chk full inj bk sr flags py' in
theoremₛ fibre_condition (random : Full_d (pairing zm) (ι w) Q' D' V')
    (hi : M.mem i j) (jr : M.mem j r) (hr : M.mem r w) (hk : M.mem k w) :
    ∃ c, (Mid).mem c D' ∧ ∀ {N : Structure.{u}} (zn : N.Models ZFC)
      (m : (Mid).Domain → N.Domain), Function.Injective m →
      (∀ x y, N.mem y (m x) ↔ ∃ a, (Mid).mem a x ∧ m a = y) →
      ∀ P', N.IsPowerSetOf P' (m (ι w)) → ∀ y, InTree_d N (m (ι w)) (m c) y →
      ∃ x, N.mem x P' ∧ Unary_d (pairing zn) (m (ι w)) (m (ι k)) x y ∧
        ∀ b, M.mem b T → Flag M W Γ b → ¬InTree_d N (m (ι w)) (m (ι b)) x := by
  obtain_dep ⟨O',op,lt,read⟩ := fibre_test Z hw py ord gmid gp ι chk full inj bk sr flags py'
  have law := checked_law Z zm ι inj full hw py
  obtain_dep ⟨A',c,n,cut,_,hn,sn,slice,_,hc⟩ := Prefix.test_condition zm law.1 py' random
    ((im).mpr hi) ((im).mpr jr) ((im).mpr hr) op lt ((im).mpr hk)
  refine ⟨c,hc,?_⟩
  intro N zn m one all P' power y tree
  have mem {x y} : N.mem (m x) (m y) ↔ (Mid).mem x y := image_member_l m one all
  have nat := image_omega_kp_l m one all (ZFC.models_zf_l zm) (ZF.modelsKP (ZFC.models_zf_l zn)) law.1
  obtain_dep ⟨x,hx,atc,hit⟩ := slice_tree zn nat power (a := m (ι k)) (A := m A') (mem.mpr hn)
    (by
      intro v hv
      obtain_dep ⟨u,hu,rfl⟩ := (all c v).mp hv
      obtain_dep ⟨_,t,ht,tu⟩ := (slice u).mp hu
      exact ⟨m t,mem.mpr ht,check_attach zm zn m one all law.1 hn tu⟩) tree
  refine ⟨x,hx,⟨m n,mem.mpr hn,
    (image_successor_iff_l (ZF.modelsKP (ZFC.models_zf_l zm)) zn.1 m one all).mp sn,atc⟩,?_⟩
  intro a ha yes bad
  have cl := check_clopen ι inj full ((bk a).mp ha)
  obtain_dep ⟨_,l,hl,dec⟩ := cl
  obtain_dep ⟨u,hu,xu⟩ := hit (m l) (mem.mpr hl)
  obtain_dep ⟨v,hv,xv⟩ := bad (m l) (mem.mpr hl)
  obtain_dep ⟨q,hq,rfl⟩ := (all A' u).mp hu
  obtain_dep ⟨s,hs,rfl⟩ := (all (ι a) v).mp hv
  have good := (cut q).mp hq
  apply good.2
  apply (read q).mpr
  obtain_dep ⟨Y,ex⟩ := expand zm (ι w) Q' (ι a)
  have hy := (expand_at zm law.1 (law.2 Q' py').1 ex hl dec good.1).mpr
    ⟨s,hs,(old_agree m one all).mp (link (CantorMass.flip xu) xv)⟩
  exact ⟨good.1,a,ha,yes,((ex q).mp hy).2⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
