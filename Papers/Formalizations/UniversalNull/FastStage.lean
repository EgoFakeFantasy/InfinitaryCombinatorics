import Formalizations.UniversalNull.FastTable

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

section
variable (M : Structure.{u})
set_predicate Failure_d / failure_m (w f d R H p) in M :=
  ⟪∃ n ∈ w, ∀ r ∈ f, entry_sat_l(r,p,R) → ∀ i ∈ w, ¬ says_sat_l(d,R,H,n,i,r)⟫

set_predicate Overtakes_d / overtakes_m (w e d R C H l p) in M :=
  ⟪∃ n ∈ w, n ∉ l ∧ ∃ j ∈ w, ∃ i ∈ w, i ∈ j ∧
    says_sat_l(e,R,C,n,j,p) ∧ says_sat_l(d,R,H,n,i,p)⟫

set_predicate Fast_d / fast_m (w f e d R C) in M :=
  ⟪∀ H, ∀ l ∈ w, ∀ x ∈ f, ∃ r ∈ f, entry_sat_l(r,x,R) ∧
    (Failure_d(w,f,d,R,H,r) ∨ Overtakes_d(w,e,d,R,C,H,l,r))⟫
end

include prep gen in
theoremₛ generic_overtake (he : M.mem e D) (pe : M.mem p e) (gp : Ω p)
    (hd : M.mem d D) (qd : M.mem q d) (gq : Ω q)
    (fast : ∀ f, M.mem f D → ent f e S → ent f d S → Fast_d M w f e d R C)
    (ok : ∀ n, M.mem n w → ∃ i, M.mem i w ∧ ∃ t, (M.mem t d ∧ Ω t) ∧ Answer_d M H n i t)
    (hl : M.mem l w) : ∃ r, Ω r ∧ Overtakes_d M w e d R C H l r := by
  obtain_dep ⟨b,gb,bp,bq⟩ := gen.directed p q gp gq
  obtainₛ E,cut := ⟪r ∈ B | failure_sat_l(w,B,d,R,H,r) ∨ overtakes_sat_l(w,e,d,R,C,H,l,r)⟫
  obtain_dep ⟨r,gr,hit⟩ := gen.meets b gb E (by
    intro x xb
    obtain_dep ⟨f,hf,xf⟩ := prep.sys.located x xb.1 xb.2.1
    have xp := prep.sys.order.trans x b p xb.1 (gen.proper b gb).1 (gen.proper p gp).1 xb.2.2 bp
    have xq := prep.sys.order.trans x b q xb.1 (gen.proper b gb).1 (gen.proper q gq).1 xb.2.2 bq
    have fe := prep.sys.drop f e hf he x p xf pe xp
    have fd := prep.sys.drop f d hf hd x q xf qd xq
    obtain_dep ⟨r,hr,rx,test⟩ := fast f hf fe fd H l hl x xf
    have pos := prep.sys.inside f hf r hr
    refine ⟨r,⟨pos.1,pos.2,rx⟩,(cut r).mpr ⟨pos.1,?_⟩⟩
    rcases test with ⟨n,hn,miss⟩ | good
    · refine .inl ⟨n,hn,?_⟩
      rintro u hu ur i hi ⟨t,td,ut,yes⟩
      have nz : u ≠ B := fun eq => KP.mem_irrefl_d kp B (eq ▸ hu)
      obtain_dep ⟨v,hv,vr,vt⟩ := prep.sys.reflect f d hf hd fd r t hr td ⟨u,⟨hu,nz,ur⟩,ut⟩
      exact miss v hv vr i hi ⟨t,td,vt,yes⟩
    exact .inr good)
  rcases ((cut r).mp hit).2 with ⟨n,hn,miss⟩ | yes
  · obtain_dep ⟨i,hi,t,⟨td,gt⟩,ans⟩ := ok n hn
    obtain_dep ⟨v,gv,vr,vt⟩ := gen.directed r t gr gt
    exact (miss v (gen.proper v gv).1 vr i hi ⟨t,td,vt,ans⟩).elim
  exact ⟨r,gr,yes⟩

include prep gen gb in
theoremₛ find_mark {K : M.Domain}
    (marks : ∀ d, M.mem d D → ∃ e C, M.mem e D ∧ ent e d S ∧ Total_d M w e R C ∧
      ∀ u, M.mem u K → ∀ f, M.mem f D → ent f e S → ent f u S → Fast_d M w f e u R C) :
    ∃ e C p, M.mem e D ∧ M.mem p e ∧ Ω p ∧ Total_d M w e R C ∧
      ∀ u, M.mem u K → ∀ f, M.mem f D → ent f e S → ent f u S → Fast_d M w f e u R C := by
  obtainₛ E,read := ⟪p ∈ B | ∃ e ∈ D, ∃ C, p ∈ e ∧ total_sat_l(w,e,R,C) ∧
    ∀ u ∈ K, ∀ f ∈ D, entry_sat_l(f,e,S) → entry_sat_l(f,u,S) → fast_sat_l(w,f,e,u,R,C)⟫
  obtain_dep ⟨p,gp,ep⟩ := gen.meets b gb E (by
    intro q hq
    obtain_dep ⟨d,hd,qd⟩ := prep.sys.located q hq.1 hq.2.1
    obtain_dep ⟨e,C,he,ed,tot,speed⟩ := marks d hd
    obtain_dep ⟨v,hv,vq⟩ := prep.sys.lift e d he hd ed q qd
    have pos := prep.sys.inside e he v hv
    exact ⟨v,⟨pos.1,pos.2,vq⟩,(read v).mpr ⟨pos.1,e,he,C,hv,tot,speed⟩⟩)
  obtain_dep ⟨_,e,he,C,hp,tot,speed⟩ := (read p).mp ep
  exact ⟨e,C,p,he,hp,gp,tot,speed⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
