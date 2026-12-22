import Formalizations.UniversalNull.SectionSup
import Formalizations.UniversalNull.SampleDensity
import Formalizations.UniversalNull.CommonColumn

/-! A section inequality holds on an actual column through the base generic. The column is chosen from the set forcing all counterexamples away. -/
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

include ord step big reg alg pr coord cols gen va vt gb oa in
theoremₛ local_section_order (ff : fn Φ B D)
    (hx : M.mem X D) (hy : M.mem Y D)
    (le : ∀ t, hit X t → hit Y t) :
    ∃ p i d, Ω p ∧ ent p i Φ ∧ BooleanZF.Meet_d pairs D V X i d ∧ ent d Y V := by
  obtainₛ I,cut := ⟪p ∈ B | ∃ x ∈ X, entry_sat_l(x,p,f) ∧ Prefix.avoidsEvent_sat_l(S,Y,x)⟫
  obtainₛ J,read := ⟪p ∈ B | p ∈ I ∨ ∀ q ∈ I, ¬ entry_sat_l(q,p,R)⟫
  obtain_dep ⟨p,gp,hp⟩ := gen.meets b gb J (by
    intro t tb
    by_cases bad : ∃ q, M.mem q I ∧ ent q t R
    · obtain_dep ⟨q,qi,qt⟩ := bad
      have qb := ((cut _).mp qi).1
      exact ⟨q,⟨qb,proper Z qb,qt⟩,(read _).mpr ⟨qb,.inl qi⟩⟩
    exact ⟨t,below_refl_l ord tb.1 tb.2.1,(read _).mpr ⟨tb.1,.inr (fun q h qt => bad ⟨q,h,qt⟩)⟩⟩)
  obtain ⟨pb,dec⟩ := (read p).mp hp
  rcases dec with yes | no
  · obtain_dep ⟨_,x,xx,xp,avoid⟩ := (cut _).mp yes
    obtain_dep ⟨xc,s,key⟩ := (coord _ _).mp xp
    have ns : Name_d M B s := ⟨W,((two_step_mem_l step key).mp xc).1,step.closed⟩
    obtain_dep ⟨s',vs⟩ := name_value_l (R := R) (z := B) (U := Ω) ns
    have hs := (two_step_fiber_l ord zf gen step gb va _).mpr ⟨x,p,s,xc,gp,key,vs⟩
    have ht := le s' ⟨x,p,s,xx,gp,key,vs⟩
    exact (Prefix.no_fiber_overlap Z ord step big reg gen va vt hy xc key gp vs avoid ht
      ⟨s',below_refl_l oa hs (proper ez hs),oa.refl _ hs⟩).elim
  obtain_dep ⟨i,hi,pi⟩ := ff.2.2 p pb
  obtain_dep ⟨d,m⟩ := alg.meet _ _ hx hi
  obtain ⟨dx,di⟩ := BooleanZF.meet_bounds_d pairs alg.order m
  refine ⟨p,i,d,gp,pi,m,(reg.2.2 _ _).mpr ⟨m.1,hy,?_⟩⟩
  intro x xd
  apply Classical.byContradiction
  intro out
  have op := (reg.1 _).mp m.1
  have xc := (op.1 _ xd).1
  obtain_dep ⟨y,yx,avoid⟩ := Prefix.gap_below Z reg hy xc out
  have yd := op.2.1 _ _ xc yx xd
  obtain_dep ⟨r,_,yr⟩ := pr.1.2.2 _ yx.1
  obtain_dep ⟨q,qr,qp⟩ := ((cols _ _ pi).2.2 _ _ yr).2 (((reg.2.2 _ _).mp di).2.2 _ yd)
  obtain_dep ⟨u,uy,uq⟩ := lift_below Z pr yr qr
  have ux := ((reg.2.2 _ _).mp dx).2.2 _ (op.2.1 _ _ yx.1 uy yd)
  exact no q ((cut q).mpr ⟨qr.1,u,ux,uq,fun v vy vu => avoid v vy
    (big.trans _ _ _ ((((reg.1 _).mp hy).1 _ vy).1) uy.1 yx.1 vu uy.2.2)⟩) qp

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
