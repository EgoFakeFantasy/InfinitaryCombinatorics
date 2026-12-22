import Formalizations.UniversalNull.TraceTickets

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
variable {Ω : M.Domain → Prop}
variable (prep : Prepared pairs w a B R D S) (gen : Generic_d M B R B Ω)
local_alias "target" => extension_l M (ZFC.models_zf_l Z) B R B Ω
local_alias "loc" => extension_l M (ZFC.models_zf_l Z) e V e (fun p => M.mem p e ∧ Ω p)
variable (gb : Ω b) (ι : M.Domain → (target).Domain)
variable (chk : ∀ x t, Check_d M b x t → Qval_d M B R B Ω t (ι x))
variable (full : ∀ x y, (target).mem y (ι x) ↔ ∃ i, M.mem i x ∧ ι i = y)
variable (inj : Function.Injective ι)
local_alias "ez" => preserves_zfc_l prep.sys.order Z gen
open RandomInput

include prep gen gb chk full inj py in
theoremₛ paid_series (bk : Book_d M w P T) {P' : (target).Domain}
    (py' : (target).IsPowerSetOf P' (ι w))
    (he : M.mem e D) (hit : ∃ p, M.mem p e ∧ Ω p)
    (paid : Paid_d pairs w T e R W) :
    ∃ L, Series (pairing ez) (ι w) P' L ∧
      ∀ i, M.mem i w → ∀ c, M.mem c T →
        (∃ q, (M.mem q e ∧ Ω q) ∧ Answer_d M W i c q) →
          ∃ U, Entry_d (target) (ι i) U L ∧ Expand_d (target) (ι w) P' (ι c) U := by
  obtain_dep ⟨G,gs,_⟩ := Generic_d.value_set_l zf prep.sys.order gen ι
    (fun x => (gval_check_map_l prep.sys.order zf gen gb ι chk x (ι x)).mpr rfl)
  have z' := ez
  let A := ι w
  let C := ι T
  let E := ι e
  let J := ι W
  have mem {x y} : (target).mem (ι x) (ι y) ↔ M.mem x y := image_member_l ι inj full
  obtainₛ Q,pq := ⟪𝒫(P')⟫
  obtainₛ K,join := ⟪A ∪ Q⟫
  obtainₛ L,_rel,read := ⟪i,U ∈ K | ∃ c ∈ C, expand_sat_l(A,P',c,U) ∧
    ∃ p ∈ E, p ∈ G ∧ answer_sat_l(J,i,c,p)⟫ using (pairing z')
  have get (i : M.Domain) (hi : M.mem i w) U (iu : Entry_d (target) (ι i) U L) :
      ∃ c, M.mem c T ∧ Expand_d (target) (ι w) P' (ι c) U ∧
        (Clopen_d (target) (ι w) P' U ∧ Cheap_d (pairing z') (ι w) (ι i) U) ∧
          ∃ p, (M.mem p e ∧ Ω p) ∧ Answer_d M W i c p := by
    obtain_dep ⟨_,_,v,hv,ex,t,ht,gt,ans⟩ := (read _ _).mp iu
    obtain_dep ⟨c,hc,rfl⟩ := (full T v).mp hv
    obtain_dep ⟨p,gp,rfl⟩ := (gs t).mp gt
    have hp := mem.mp ht
    have yes := (image_answers Z z' ι inj full).mp ans
    exact ⟨c,hc,ex,cheap_expand Z prep.omega py z' ι inj full bk py' hc
      (paid.1 i hi c hc p hp yes) ex,p,⟨hp,gp⟩,yes⟩
  refine ⟨L,⟨?_,?_,?_⟩,?_⟩
  · intro i U V hi iu iv
    obtain_dep ⟨n,hn,rfl⟩ := (full w i).mp hi
    obtain_dep ⟨b,hb,u,_,p,gp,bp⟩ := get n hn U iu
    obtain_dep ⟨c,hc,v,_,q,gq,cq⟩ := get n hn V iv
    have g := prep.sys.local_generic Z he gen hit
    obtain_dep ⟨r,gr,rp,rq⟩ := g.directed p q gp gq
    have eq := paid.2 r gr.1 n hn b hb c hc ⟨p,gp.1,rp,bp⟩ ⟨q,gq.1,rq,cq⟩
    subst c
    exact z'.1.eq_of_same_members U V (fun x => (u x).trans (v x).symm)
  · intro i U hi iu
    obtain_dep ⟨n,hn,rfl⟩ := (full w i).mp hi
    obtain_dep ⟨_,_,_,⟨cl,_⟩,_⟩ := get n hn U iu
    exact open_of_clopen cl
  · intro i l U hi sl _ iu
    obtain_dep ⟨n,hn,rfl⟩ := (full w i).mp hi
    obtain_dep ⟨_,_,_,⟨_,r,_,sr,cost⟩,_⟩ := get n hn U iu
    have eq := z'.1.eq_of_same_members r l (fun x => (sr x).trans (sl x).symm)
    subst r
    exact light z' P' cost
  rintro i hi c hc ⟨q,⟨hq,gq⟩,ans⟩
  obtain_dep ⟨U,ex⟩ := expand z' (ι w) P' (ι c)
  refine ⟨U,(read _ _).mpr ⟨(join _).mpr (.inl (mem.mpr hi)),
    (join _).mpr (.inr ((pq U).mpr fun x hx => ((ex x).mp hx).1)),
    ι c,mem.mpr hc,ex,ι q,mem.mpr hq,(gs _).mpr ⟨q,gq,rfl⟩,?_⟩,ex⟩
  exact (image_answers Z z' ι inj full).mpr ans

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
