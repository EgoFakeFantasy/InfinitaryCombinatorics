import Formalizations.UniversalNull.ClopenSections
import Formalizations.UniversalNull.OverlapTrace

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

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate OpenTiles_d / openTiles_m (w P B D V Φ Ψ L I) in M using I₀ :=
  ⟪∀ d, d ∈ I ↔ d ∈ D ∧ ∃ p ∈ B, ∃ U i j,
    CantorMass.clopen_sat_l(w,P,U) ∧ (∃ x, x ∈ U) ∧ entry_sat_l(p,U,L) ∧
    entry_sat_l(p,i,Φ) ∧ entry_sat_l(U,j,Ψ) ∧ BooleanZF.meet_sat_d(D,V,i,j,d)⟫

include Z alg in
theoremₛ open_tiles (w P B Φ Ψ L : M.Domain) :
    ∃ I Y, OpenTiles_d pairs w P B D V Φ Ψ L I ∧ BooleanZF.Bsup_d pairs D V I Y := by
  obtainₛ I,read := ⟪d ∈ D | ∃ p ∈ B, ∃ U i j,
    CantorMass.clopen_sat_l(w,P,U) ∧ (∃ x, x ∈ U) ∧ entry_sat_l(p,U,L) ∧
    entry_sat_l(p,i,Φ) ∧ entry_sat_l(U,j,Ψ) ∧ BooleanZF.meet_sat_d(D,V,i,j,d)⟫ using pairs
  obtain_dep ⟨Y,sup⟩ := alg.sup I (fun _ h => ((read _).mp h).1)
  exact ⟨I,Y,read,sup⟩

include Z hw in
theoremₛ clopen_part_of_open (rand : Full_d pairs w P D V) (hs : M.mem s D)
    (op : Open_d M w P U) (le : Almost_d pairs w P s U) :
    ∃ r, M.mem r D ∧ ent r s V ∧ ∃ C, Clopen_d M w P C ∧
      M.MemberSubset C U ∧ M.MemberSubset r C := by
  have py := rand.2.1.1
  obtain ⟨ms,pos⟩ := (rand.1 _).mp hs
  apply Classical.byContradiction
  intro no
  have small := clopen_part Z hw rand hs op (fun r hr rs C cl cu rc => no
    ⟨r,hr,(rand.2.1.2.2.2.1 _ hr _ hs).mpr rs,C,cl,cu,rc⟩)
  apply pos
  refine ⟨ms.1,?_⟩
  intro i hi
  obtain_dep ⟨j,sj,hj⟩ := hw.1.2 i hi
  obtain_dep ⟨W,ew,yes⟩ := small _ hj
  obtain_dep ⟨V,ev,neg⟩ := le _ hj
  obtain_dep ⟨O,eo,un⟩ := error_add Z hw py hj sj.predecessor_mem ew ev
  refine ⟨O,eo.1,eo.2,?_⟩
  intro x hx
  by_cases h : M.mem x U
  · exact (un _).mpr (.inl (yes _ hx h))
  exact (un _).mpr (.inr (neg _ hx h))

include Z hw py ord gen inj all in
theoremₛ trace_cell (nat : (Ext).IsOmega (ι w)) (random : rand) (hs : (Ext).mem s' A')
    (cl : Clopen_d Ext (ι w) P' U') (su : (Ext).MemberSubset s' U') :
    ∃ U, Clopen_d M w P U ∧ (∃ x, M.mem x U) ∧ ex U U' := by
  have power := random.2.1.1
  obtain_dep ⟨U,cu,tr⟩ := old_clopen Z ez ι inj all hw nat py power cl
  have dense := ((checked_law Z ez ι inj all hw py).2 P' power).1
  have exp : ex U U' := by
    apply expand_unique ez nat dense cl
    intro x
    constructor
    · intro hx
      obtain ⟨u,hu,rfl⟩ := (all _ _).mp hx
      exact ⟨(mem').mpr (cu.1 _ hu),(tr u (cu.1 _ hu)).mpr hu⟩
    rintro ⟨hp,hx⟩
    obtain ⟨u,hu,rfl⟩ := (all _ _).mp hp
    exact (mem').mpr ((tr _ hu).mp hx)
  refine ⟨U,cu,?_,exp⟩
  apply Classical.byContradiction
  intro empty
  obtain ⟨ms,pos⟩ := (random.1 _).mp hs
  apply pos
  refine ⟨ms.1,?_⟩
  intro i hi
  obtain_dep ⟨O,eo,_⟩ := empty_error ez nat P' i
  refine ⟨O,eo.1,eo.2,?_⟩
  intro x h
  obtain_dep ⟨y,hy,_⟩ := ((exp x).mp (su _ h)).2 i hi
  obtain ⟨u,hu,_⟩ := (all _ _).mp hy
  exact (empty ⟨u,hu⟩).elim

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
