import Formalizations.UniversalNull.PreparationCapture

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
variable (sys : Fibres M B R z D S) (gen : Generic_d M B R z Ω)
local_alias "target" => extension_l M (ZFC.models_zf_l Z) B R z Ω
local_alias "loc" => extension_l M (ZFC.models_zf_l Z) e R z (fun p => M.mem p e ∧ Ω p)

include sys gen in
theoremₛ generic_capture (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w a)
    (unc : ¬ card a w) (ccc : ∀ e, M.mem e D → Ccc_d M pairs w e R z)
    (play : ∀ f, M.mem f D → ∃ H, Strategy_d pairs D S f a H)
    (hd : M.mem d D) (hit : ∃ b, M.mem b d ∧ Ω b) (small : card I a) (U : M.Domain) :
    ∃ e, M.mem e D ∧ ent e d S ∧ (∃ p, M.mem p e ∧ Ω p) ∧ Capture_d M B R z I U e := by
  obtainₛ E,read := ⟪p ∈ B | ∃ e ∈ D, entry_sat_l(e,d,S) ∧ p ∈ e ∧ capture_sat_l(B,R,z,I,U,e)⟫
  obtain_dep ⟨b,bd,gb⟩ := hit
  obtain_dep ⟨r,gr,hr⟩ := gen.meets b gb E (by
    intro q hq
    obtain_dep ⟨f,hf,qf⟩ := sys.located q hq.1 hq.2.1
    have fd := sys.drop f d hf hd q b qf bd hq.2.2
    obtain_dep ⟨H,strat⟩ := play f hf
    obtain_dep ⟨e,he,ef,cap⟩ := capture Z hw inf unc sys ccc strat small U
    obtain_dep ⟨p,pe,pq⟩ := sys.lift e f he hf ef q qf
    have pos := sys.inside e he p pe
    exact ⟨p,⟨pos.1,pos.2,pq⟩,(read p).mpr ⟨pos.1,e,he,sys.trans e f d he hf hd ef fd,pe,cap⟩⟩)
  obtain_dep ⟨_,e,he,ed,re,cap⟩ := (read r).mp hr
  exact ⟨e,he,ed,⟨r,re,gr⟩,cap⟩

include Z sys gen in
theoremₛ read_row (he : M.mem e D) (hit : ∃ b, M.mem b e ∧ Ω b)
    (cap : Capture_d M B R z I U e) (hi : M.mem i I)
    (lower : Lower_d M B R z (fun p => ent i p U)) :
    (∃ q, Ω q ∧ ent i q U) ↔ ∃ p, (M.mem p e ∧ Ω p) ∧ ent i p U := by
  refine ⟨?_,fun ⟨p,h,hp⟩ => ⟨p,h.2,hp⟩⟩
  rintro ⟨q,gq,iq⟩
  have localGen := sys.local_generic Z he gen hit
  obtain_dep ⟨b,hb⟩ := localGen.inhabited
  obtainₛ E,read := ⟪p ∈ e | entry_sat_l(i,p,U) ∨
    ∀ r ∈ e, entry_sat_l(r,p,R) → ¬ entry_sat_l(i,r,U)⟫
  obtain_dep ⟨p,hp,ep⟩ := localGen.meets b hb E (by
    intro r hr
    by_cases has : ∃ u, M.mem u e ∧ ent u r R ∧ ent i u U
    · obtain_dep ⟨u,hu,ur,iu⟩ := has
      exact ⟨u,⟨hu,(sys.inside e he u hu).2,ur⟩,(read u).mpr ⟨hu,.inl iu⟩⟩
    exact ⟨r,below_refl_l (sys.localOrder he) hr.1 hr.2.1,
      (read r).mpr ⟨hr.1,.inr fun u hu ur iu => has ⟨u,hu,ur,iu⟩⟩⟩)
  rcases ((read p).mp ep).2 with ip | neg
  · exact ⟨p,hp,ip⟩
  obtain_dep ⟨s,gs,sp,sq⟩ := gen.directed p q hp.2 gq
  have ps := gen.proper s gs
  obtain_dep ⟨r,hr,rp,y,hy,_,iy,ry⟩ := cap i hi p hp.1 s ⟨ps.1,ps.2,sp⟩
    (lower q s (gen.proper q gq).1 ⟨ps.1,ps.2,sq⟩ iq)
  have pr := sys.inside e he r hr
  exact (neg r hr rp (lower y r hy ⟨pr.1,pr.2,ry⟩ iy)).elim

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
