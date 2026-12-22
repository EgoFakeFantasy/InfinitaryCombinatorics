import Formalizations.UniversalNull.TrialInduction
import Formalizations.UniversalNull.TrialRescale
import Formalizations.UniversalNull.SampleObligations

/-! Simultaneous approximation for a prescribed finite family of events
and for all mesh indices below a prescribed internal natural. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
open Birth
variable {C O N v u o : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "fin" => Finite_d pairs w
local_alias "prod" => M.IsCartesianProduct pairs
variable {a₀ a₁ c₀ c₁ j₀ j₁ t₀ t₁ f₀ f₁ D₀ D₁ d₀ d₁ X₀ X₁ Y₀ Y₁ u₀ u₁ r₀ r₁ : M.Domain}
open Mesh

section
variable (M : Structure.{u})
set_predicate UpToThree_d / upToThree_m (k l) in M :=
  ⟪∃ i j m, Formula.satisfies_isSuccessor_iff(i,l) ∧ Formula.satisfies_isSuccessor_iff(j,i) ∧
    Formula.satisfies_isSuccessor_iff(m,j) ∧ (k ∈ m ∨ Formula.satisfies_extensionalEq_iff_eq(k,m))⟫
end

section
variable (K₀ : kpair_convention_l.Interpretation M)
set_predicate CheckMeshes_d / checkMeshes_m (A f F E m D) in M using K₀ :=
  ⟪∀ x ∈ E, x ∈ A → ∀ n ∈ m, ∀ r k l, entry_sat_l(x,r,f) → entry_sat_l(n,k,r) →
    countCell_sat_l(F,x,n,l,D) → upToThree_sat_l(k,l) ∧ upToThree_sat_l(l,k)⟫
end

theoremₛ three_iff {hw : M.IsOmega w} (k l : Mesh Z hw) :
    UpToThree_d M k.val l.val ↔ k ≤ l+(1+1+1) := by
  have eq {a b d} (h : M.SuccessorOf a d) (g : M.SuccessorOf b d) : a = b :=
    Z.1.eq_of_same_members _ _ fun x => (h x).trans (g x).symm
  rw [← add_assoc,← add_assoc,← bound_index]
  constructor
  · rintro ⟨i,j,m,e,u,v,le⟩
    have ei := eq e (Mesh.succ l)
    subst i
    have ej := eq u (Mesh.succ (l+1))
    subst j
    have em := eq v (Mesh.succ (l+1+1))
    exact em ▸ le
  exact fun le => ⟨_,_,_,Mesh.succ l,Mesh.succ (l+1),Mesh.succ (l+1+1),le⟩

theoremₛ cell_bound {hw : M.IsOmega w} (n : Mesh Z hw)
    (cell : Cell_d pairs n.val l D X) : M.mem l w :=
  cell.1.elim ((hw.isOrdinal kp).transitive _ n.mem l) (fun e => e.symm ▸ n.mem)

theoremₛ charge_trial_mesh (hw : M.IsOmega w) (alg : BooleanZF.Boolean_d pairs A R z)
    (pr : Charge_d pairs w A R z f) (pan : Panel_d pairs A R z J F)
    (voters : ∀ a, M.mem a A → ∀ r, ent a r f → NonzeroValue_d M r →
      ∃ U, M.mem a U ∧ ∀ l, M.mem l w → ∀ j, KPair_d M j l U → M.mem j J ∧ ent j U F)
    (space : TrialSpace_d pairs w J I) (fe : fin E) (hm : M.mem m w) :
    ∃ D, M.mem D I ∧ CheckMeshes_d pairs A f F E m D := by
  obtain ⟨v,hv,test⟩ := charge_finite_trial Z hw alg pr pan voters fe
  let c : Mesh Z hw := ⟨v,hv⟩
  let b : Mesh Z hw := ⟨m,hm⟩
  let p := buffer c b + 1 + c
  obtain ⟨a,neg⟩ := alg.imp z z alg.bot_mem alg.bot_mem
  have top x (hx : M.mem x A) : ent x a R := by
    apply (neg.2 x hx).mpr
    exact fun y h => (BooleanZF.meet_bounds_d pairs alg.order h).2
  obtain ⟨D,dj,fd,_,ac,old⟩ := test _ p.mem _ neg.1
  obtain ⟨_,_,ff⟩ := pr.1
  obtain ⟨t,_,at'⟩ := ff.2.2 _ neg.1
  have scale : Near (size Z hw fd) p c := by
    have h := (charge_accurate_iff Z pr at' p c fd).mp ac
    have et : digit (pr.2.1 _ _ at').1 p = p :=
      Mesh.ext ((pr.2.1 _ _ at').2.2 top _ _ (digit_entry (pr.2.1 _ _ at').1 p))
    exact et ▸ h
  have big := large_trial scale
  refine ⟨D,(space D).mpr ⟨dj,fd,(size_pos (Z := Z) (hw := hw) fd).mp
    (lt_of_le_of_lt (Mesh.nonneg _) big)⟩,?_⟩
  rintro x xe hx i im r k l xr ik ⟨X,vote,cell⟩
  let n : Mesh Z hw := ⟨i,(hw.isOrdinal kp).transitive m hm i im⟩
  let q : Mesh Z hw := ⟨l,cell_bound Z n cell⟩
  have sub : M.MemberSubset X D := fun j h => ((vote j).mp h).1
  have fx := ZF.finite_subset_l pairs zf fd sub
  have meet := BooleanZF.meet_comm_d pairs (BooleanZF.meet_of_le_l pairs alg.order hx neg.1 (top _ hx))
  have acc := (charge_accurate_iff Z pr xr p c fx).mp (old _ xe hx _ _ meet vote)
  have band := ((within_iff n q fd fx sub).mp (within Z hw n.mem cell)).2
  have result := rescale (pr.2.1 _ _ xr).1 big ((Mesh.lt_iff n b).mpr im).le scale acc band
  rw [← digit_at (pr.2.1 _ _ xr).1 (n := n) ik]
  exact ⟨(three_iff Z _ q).mpr result.1,(three_iff Z q _).mpr result.2⟩

theoremₛ trial_mesh (hw : M.IsOmega w) (alg : BooleanZF.Boolean_d pairs A R z)
    (pr : Probability_d pairs w A R z f) (all : Copies_d pairs w A R z J F)
    (space : TrialSpace_d pairs w J I) (fe : fin E) (hm : M.mem m w) :
    ∃ D, M.mem D I ∧ CheckMeshes_d pairs A f F E m D :=
  charge_trial_mesh Z hw alg (charge_of_price Z pr) all.1 (voters_of_price Z hw alg pr all) space fe hm

end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
