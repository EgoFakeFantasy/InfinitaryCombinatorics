import Formalizations.UniversalNull.RepresentativeNames
import Formalizations.UniversalNull.OpenTiles
import Formalizations.UniversalNull.ClopenOverlap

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
open RandomInput
variable {Φ Ψ Λ Ξ Δ Θ Φ₁ Ψ₁ Λ₁ Δ₁ y₁ B₁ G₁ H₁ N₁ O₁ : M.Domain}
open Forest Insertion Samples.Pricing
variable (ord : Cond_order_d M B R B) (step : Two_step_d M B R B b A T W C S)
    (big : Cond_order_d M C S C) (reg : Forest.Regular_d M C S D V z)
    (alg : BooleanZF.Cba_d pairs D V z)
    (pr : Projection_d pairs C S B R f)
    (coord : ∀ x p, ent x p f ↔ M.mem x C ∧ ∃ s, KPair_d M x p s)
    (base : Forest.Regular_d M B R K H z) (emb : Embedding_d pairs C f K H z D V F E)
    (cols : StageColumns_d M B R f D Φ)
variable {Ω : M.Domain → Prop} (gen : Generic_d M B R B Ω)
local_alias "Ext" => extension_l M zf B R B Ω
local_alias "ez" => preserves_zfc_l ord Z gen
local_alias "tar" => kpair_interpretation_l Ext (And.left ez) (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
local_alias "hit" => Prefix.InFiber M Z B R Ω
variable {A' T' P' s' t' u' v' K' H' z' g' X' Y' G' r' Γ : (Ext).Domain}
    (va : Qval_d M B R B Ω A A') (vt : Qval_d M B R B Ω T T') (gb : Ω b)
    (oa : Cond_order_d Ext A' T' A')
variable (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
variable (vp : Qval_d M B R B Ω t P')
    (ι : M.Domain → (Ext).Domain)
    (chk : ∀ x t, Check_d M b x t → Qval_d M B R B Ω t (ι x))
    (inj : Function.Injective ι)
    (all : ∀ q v, (Ext).mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    {O' C' L' U' V' : (Ext).Domain}
local_alias "mem'" => image_member_l ι inj all
local_alias "rand" => Full_d tar (ι w) P' A' T'
local_alias "ex" => fun u v => Expand_d (Ext) (ι w) P' (ι u) v
variable (nat : (Ext).IsOmega (ι w)) (random : rand)

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate ApproxReport_d / approxReport_m (w P A Γ E X n U) bound in M using I₀ :=
  ⟪∃ v Y, (CantorMass.meas_sat_l(w,P,v) ∧
    ∃ y, rawSection_sat_l(Γ,E,X,y) ∧ RandomInput.represents_sat_l(w,P,A,v,y)) ∧ RandomInput.expand_sat_l(w,P,U,Y) ∧
    closeClopen_sat_l(w,P,n,v,Y)⟫

variable (M : Structure.{u}) in
set_predicate CellQuote_d / cellQuote_m (B R b k t A W X n U p) in M :=
  ⟪∃ G r y i l, gname_sat_l(B,b,G) ∧ poolEval_sat_l(B,b,W,r) ∧ name_sat_l(B,r) ∧
    check_sat_l(b,X,y) ∧ check_sat_l(b,n,i) ∧ check_sat_l(b,U,l) ∧
    force_closed_read_l[⟨approxReport_m,approxReport_m_freeClosed⟩]
      (rowₛ[k,t,A,G,r,y,i,l],B,R,B,p,B)⟫

include ord gen va stage vp chk inj all in
theoremₛ cell_quote_truth (hx : M.mem X D) (n U : M.Domain) :
    (∃ p, Ω p ∧ CellQuote_d M B R b k t A W X n U p) ↔
      ∃ X' U', Meas_d tar (ι w) P' X' ∧
        (∀ s, hit X s ↔ (Ext).mem s A' ∧ Almost_d tar (ι w) P' s X') ∧
        ex U U' ∧ CloseClopen_d tar (ι w) P' (ι n) X' U' := by
  obtain_dep ⟨_,hb,_,_,_,_,_,step,_,_,_,_,_,_,_,reg,_,_,ev,_⟩ := stage
  have law G r y i l (ng : Gname_d (M := M) B b G) (pool : PoolEval_d M B b W r)
      (cy : Check_d M b X y) (ci : Check_d M b n i) (cl : Check_d M b U l)
      (Γ r' : (Ext).Domain) (vg : Qval_d M B R B Ω G Γ) (vr : Qval_d M B R B Ω r r') :=
    let γ : Env M 8 := ⟨Surface.sp_cons k (Surface.sp_cons t (Surface.sp_cons A (Surface.sp_cons G (Surface.sp_cons r (Surface.sp_cons y (Surface.sp_cons i (Surface.sp_cons l (Fin.elim0)))))))),fun _ => B⟩
    let η : Env (Ext) 8 := ⟨Surface.sp_cons (ι w) (Surface.sp_cons P' (Surface.sp_cons A' (Surface.sp_cons Γ (Surface.sp_cons r' (Surface.sp_cons (ι X) (Surface.sp_cons (ι n) (Surface.sp_cons (ι U) (Fin.elim0)))))))),fun _ => Γ⟩
    have vals : ∀ i, Qval_d M B R B Ω (γ.bound i) (η.bound i) :=
      Fin.cases (chk _ _ ev.1) (Fin.cases vp (Fin.cases va (Fin.cases vg (Fin.cases vr (Fin.cases (chk _ _ cy) (Fin.cases (chk _ _ ci) (Fin.cases (chk _ _ cl) (fun i => i.elim0))))))))
    have tr := gname_value_l zf ord gen ng vg ι chk
    have conv : ApproxReport_d tar (ι w) P' A' Γ r' (ι X) (ι n) (ι U) ↔
        ∃ X' U', Meas_d tar (ι w) P' X' ∧
          (∀ s, hit X s ↔ (Ext).mem s A' ∧ Almost_d tar (ι w) P' s X') ∧
          ex U U' ∧ CloseClopen_d tar (ι w) P' (ι n) X' U' := by
      constructor
      · rintro ⟨Y,V,⟨my,d,raw,rep⟩,exp,close⟩
        have read := (raw_section Z ord step reg gen ι inj all tr chk pool vr hx d).mp raw
        exact ⟨Y,V,my,fun s => (read s).symm.trans (rep s),exp,close⟩
      rintro ⟨Y,V,my,read,exp,close⟩
      have zz := preserves_zfc_l ord Z gen
      let w' := ι w
      obtainₛ d,rep := ⟪s ∈ A' | CantorMass.almost_sat_l(w',P',s,Y)⟫ using tar
      exact ⟨Y,V,⟨my,d,(raw_section Z ord step reg gen ι inj all tr chk pool vr hx d).mpr
        (fun s => (rep s).trans (read s).symm),rep⟩,exp,close⟩
    (forcing_closed_truth_l zf ord gen approxReport_m approxReport_m_freeClosed γ η vals).trans
      ((approxReport_sat_l tar (ez).1 η).trans conv)
  constructor
  · rintro ⟨p,gp,G,r,y,i,l,ng,pool,nr,cy,ci,cl,force⟩
    obtain_dep ⟨Γ,vg⟩ := name_value_l (R := R) (z := B) (U := Ω) ng.1
    obtain_dep ⟨r',vr⟩ := name_value_l (R := R) (z := B) (U := Ω) nr
    exact (law G r y i l ng pool cy ci cl Γ r' vg vr).mp ⟨p,gp,force⟩
  intro h
  obtain_dep ⟨G,ng⟩ := gname_exists_l zf hb
  obtain_dep ⟨r,pool,nr⟩ := pool_eval Z step
  obtain_dep ⟨Γ,vg⟩ := name_value_l (R := R) (z := B) (U := Ω) ng.1
  obtain_dep ⟨r',vr⟩ := name_value_l (R := R) (z := B) (U := Ω) nr
  obtain_dep ⟨y,cy,_⟩ := zf_check_l M zf hb X
  obtain_dep ⟨i,ci,_⟩ := zf_check_l M zf hb n
  obtain_dep ⟨l,cl,_⟩ := zf_check_l M zf hb U
  obtain_dep ⟨p,gp,force⟩ := (law G r y i l ng pool cy ci cl Γ r' vg vr).mpr h
  exact ⟨p,gp,G,r,y,i,l,ng,pool,nr,cy,ci,cl,force⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
