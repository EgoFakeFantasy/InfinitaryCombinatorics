import Formalizations.UniversalNull.ReorderExtension
import Formalizations.UniversalNull.PrefixSwaps
import Formalizations.UniversalNull.MergeForest

/-! A single ground key swap separates the active keys of any two trees in a prefix extension. -/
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
open Forest Insertion BooleanZF Support RandomInput Prefix
variable {N₀ : Structure.{u}} (Z' : N₀.Models ZFC) (ι : M.Domain → N₀.Domain)
    (inj : Function.Injective ι) (all : ∀ x y, N₀.mem y (ι x) ↔ ∃ t, M.mem t x ∧ ι t = y)
local_alias "tar" => kpair_interpretation_l N₀ Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "mem" => image_member_l ι inj all
local_alias "edge" => image_entry_iff_l ι inj all (KP.exists_pair kp) Z'.1
variable {l' k' x' y' P' X' T' R' b' D' V' p' q' : N₀.Domain}
    (prodX : M.IsCartesianProduct pairs X w P)
    (py' : N₀.IsPowerSetOf P' (ι w))
    (sys : System_d tar (ι w) P' X' T' R' (ι b) D' V')
    (fam : Family_d pairs w P X F)
    (src : Cond_order_d N₀ T' R' T')
    (high : ∀ a, N₀.mem a T' → Entry_d N₀ a (ι b) R')

include hw py Z' inj all prodX py' sys fam src high in
theoremₛ shift_trees (hp : N₀.mem p' D') (hq : N₀.mem q' D') :
    ∃ σ, M.mem σ F ∧ ∀ r, N₀.mem r D' → Reindexed_d N₀ (ι w) (ι P) (ι σ) p' r →
      ∃ a, N₀.mem a D' ∧ Entry_d N₀ a r V' ∧ Entry_d N₀ a q' V' := by
  have law := checked_law Z Z' ι inj all hw py
  have dense := (law.2 P' py').1
  obtain_dep ⟨fp,i,hi,li⟩ := (sys.2.1 _).mp hp
  obtain_dep ⟨fq,j,hj,lj⟩ := (sys.2.1 _).mp hq
  obtain_dep ⟨n',hn',iw,jw⟩ := join_nat Z' law.1 hi hj
  obtain_dep ⟨n,hn,rfl⟩ := (all _ _).mp hn'
  obtain_dep ⟨φ,sw,away⟩ := fresh_swap Z hw hn
  obtain_dep ⟨N,σ,hN,pc,key⟩ := whole_keys Z hw py prodX sw
  refine ⟨σ,(fam σ).mpr ⟨N,hN,pc⟩,?_⟩
  intro r hr pr
  obtain_dep ⟨fr,m,hm,lr⟩ := (sys.2.1 _).mp hr
  have empty k (hk : N₀.mem k (ι w)) (kn : N₀.mem k (ι n)) x (hx : N₀.mem x P') :
      Forest.Label_d N₀ r k x (ι b) := by
    obtain_dep ⟨u,hu,xu⟩ := dense.2 x hx m hm
    obtain_dep ⟨l,hl,y,hy,uy⟩ := points_in_extension Z Z' ι inj all prodX pc hk hu
    have out : ¬ N₀.mem l i := by
      intro il
      obtain_dep ⟨k₀,_,l₀,_,edge,rfl,rfl,rfl,rfl⟩ := pull_piece_point Z Z' ι inj all uy
      exact away _ ((mem).mp kn) _ (key _ _ _ _ edge).1 ((mem).mp (iw _ il))
    exact lr.2 _ hk u (dense.1 u hu) _ hx (flip xu) _
      ((pr _ hk _ hu _ hl _ hy uy _).mpr (li.1 _ hl out _ (dense.1 y hy)))
  obtain_dep ⟨a,ha,ar,aq,_⟩ := merge_forest Z' law.1 sys src hr hq (by
    intro k hk x hx a c ra qc
    by_cases kn : N₀.mem k (ι n)
    · have eq := Forest.unique Z' fr (empty k hk kn x hx) ra
      exact .inr (eq ▸ high c (Forest.label_mem Z' fq qc))
    have eq := Forest.unique Z' fq (lj.1 k hk (fun kj => kn (jw k kj)) x hx) qc
    exact .inl (eq ▸ high a (Forest.label_mem Z' fr ra)))
  exact ⟨a,ha,ar,aq⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
