import Formalizations.UniversalNull.SplitGraph

/-! Uniqueness over the ground model for full embeddings of the same generic extension. Induction is internal to the target, on the two evaluated graphs. -/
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
open Forest Insertion
variable (od : Cond_order_d M D V D) (oc : Cond_order_d M C S C)
    (pr : Projection_d pairs C S D V f)
    {Ω : M.Domain → Prop} (gen : Generic_d M D V D Ω)
open Samples Samples.Pricing
variable (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
local_alias "atD" => extension_l M zf D V D
local_alias "interp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "valD" => Qval_d M D V D
local_alias "ezD" => preserves_zfc_l od Z
local_alias "chkD" => fun Ω (e : M.Domain → (atD Ω).Domain) =>
  ∀ x s, Check_d M b x s → Qval_d M D V D Ω s (e x)

section
variable (M : Structure.{u})
set_predicate SameValue_d / sameValue_m (t F H) bound in M :=
  ⟪∀ x y, entry_sat_l(t,x,F) → entry_sat_l(t,y,H) → Formula.satisfies_extensionalEq_iff_eq(x,y)⟫
end

include Z in
theoremₛ graph_induction (F H : M.Domain)
    (step : ∀ t, (∀ s i, ent s i t → SameValue_d M s F H) → SameValue_d M t F H) :
    ∀ t, SameValue_d M t F H := by
  let ρ := ((Definable.nilEnv F).push H).push F
  let φ : UnarySchema 2 := {code := closedₛ[sameValue_m_freeClosed] sameValue_m}
  have read t : φ.denote ρ t ↔ SameValue_d M t F H := readₛ sameValue_sat_l M Z.1 (ρ.push t)
  intro t
  refine (read _).mp (entry_ind_l (check_ind_l M zf) φ ρ ?_ t)
  exact fun t ih => (read _).mpr (step t (fun s i si => (read s).mp (ih _ _ si)))

variable (j : M.Domain → (atD Ω).Domain) (chk : chkD Ω j) (ji : Function.Injective j)
    (jf : ∀ x v, (atD Ω).mem v (j x) ↔ ∃ y, M.mem y x ∧ j y = v)
    {N₁ : Structure.{u}} (Z' : N₁.Models ZFC)
    (m n : (atD Ω).Domain → N₁.Domain) (mi : Function.Injective m) (ni : Function.Injective n)
    (mf : ∀ x v, N₁.mem v (m x) ↔ ∃ y, (atD Ω).mem y x ∧ m y = v)
    (nf : ∀ x v, N₁.mem v (n x) ↔ ∃ y, (atD Ω).mem y x ∧ n y = v)
    (same : ∀ p, m (j p) = n (j p))

include od gen hb chk ji jf Z' mi ni mf nf same in
theoremₛ extension_rigidity (v : (atD Ω).Domain) : m v = n v := by
  obtain_dep ⟨t,⟨W,tw,closed⟩,tv⟩ := value_name_l (M := M) (B := D) (R := V) (z := D) (U := Ω) v
  have names s (sw : M.mem s W) : Name_d M D s := ⟨W,sw,closed⟩
  obtain_dep ⟨G,_,graph⟩ := ng_graph_l od zf gen hb names j chk
  have k := ZF.modelsKP (ZFC.models_zf_l (ezD gen))
  have left := image_entry_iff_l m mi mf (KP.exists_pair k) Z'.1
  have right := image_entry_iff_l n ni nf (KP.exists_pair k) Z'.1
  have old := image_entry_iff_l j ji jf (KP.exists_pair kp) (ezD gen).1
  have key := (graph (j t) v).mpr ⟨t,tw,rfl,tv⟩
  suffices h : ∀ p, SameValue_d N₁ p (m G) (n G) from
    h _ _ _ ((left _ _ _).mp key) ((same t).symm ▸ (right _ _ _).mp key)
  refine graph_induction Z' _ _ ?_
  intro p ih a c pa pc
  obtain_dep ⟨x,y,xy,rfl,rfl⟩ := image_entry_pull_l k Z'.1 m mi mf pa
  obtain_dep ⟨u,w,uw,eq,rfl⟩ := image_entry_pull_l k Z'.1 n ni nf pc
  obtain_dep ⟨s,sw,rfl,sy⟩ := (graph _ _).mp xy
  obtain_dep ⟨r,_,rfl,rw⟩ := (graph _ _).mp uw
  obtain rfl := ji (ni (eq.trans (same s)))
  obtain rfl := qval_unique_l sy rw
  have child z (zy : (atD Ω).mem z y) : m z = n z := by
    obtain_dep ⟨l,i,li,_,lz⟩ := (qval_mem_l od zf gen sy).mp zy
    have lg := (graph _ _).mpr ⟨l,(supp_entry_l M closed sw li).1,rfl,lz⟩
    have sub := (left _ _ _).mp ((old _ _ _).mp li)
    exact ih _ _ sub _ _ ((left _ _ _).mp lg) ((same l).symm ▸ (right _ _ _).mp lg)
  apply Z'.1.eq_of_same_members
  intro z
  refine (mf _ _).trans (Iff.trans ?_ (nf _ _).symm)
  exact exists_congr fun x => and_congr_right fun h => by rw [child _ h]

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
