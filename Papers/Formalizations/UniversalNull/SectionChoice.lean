import Formalizations.UniversalNull.ActualPrices
import Formalizations.UniversalNull.CheckedExtension

/-! Select a ground name whose defining property holds in every generic extension of the first order. The family of closed sets is taken there as well. -/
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
open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open Mesh Birth RandomInput
open Samples.Disintegration
open YesMetaZFC.SetTheory.Internal
open Forest Insertion Samples.Pricing
variable (ord : Cond_order_d M B R B) (step : Two_step_d M B R B b A T W C S)
    (big : Cond_order_d M C S C) (reg : Forest.Regular_d M C S D V z)
    (alg : BooleanZF.Cba_d pairs D V z)
    (pr : Projection_d pairs C S B R f)
    (coord : ∀ x p, ent x p f ↔ M.mem x C ∧ ∃ s, KPair_d M x p s)
    (base : Forest.Regular_d M B R K H z) (emb : Embedding_d pairs C f K H z D V F E)
variable {Ω : M.Domain → Prop} (gen : Generic_d M B R B Ω)
local_alias "Ext" => extension_l M zf B R B Ω
local_alias "ez" => preserves_zfc_l ord Z gen
local_alias "tar" => kpair_interpretation_l Ext (And.left ez) (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
local_alias "hit" => Prefix.InFiber M Z B R Ω
variable {A' T' P' s' t' u' v' K' H' z' g' X' Y' G' r' Γ : (Ext).Domain}
    (va : Qval_d M B R B Ω A A') (vt : Qval_d M B R B Ω T T') (gb : Ω b)
    (oa : Cond_order_d Ext A' T' A') (ro : Forest.Regular_d Ext A' T' K' H' z')
    (ba : BooleanZF.Cba_d tar K' H' z')

variable (ι : M.Domain → (Ext).Domain) (inj : Function.Injective ι)
    (all : ∀ a y, (Ext).mem y (ι a) ↔ ∃ x, M.mem x a ∧ ι x = y)
    (read : ∀ x, (Ext).mem x Γ ↔ ∃ p, Ω p ∧ ι p = x)
    (chk : ∀ a u, Check_d M b a u → Qval_d M B R B Ω u (ι a))
local_alias "edge" => image_entry_iff_l ι inj all (KP.exists_pair kp) (And.left ez)
local_alias "member" => image_member_l ι inj all

variable (hw : M.IsOmega w) (py : pow P w) (names : FactorNames_d M B R A T t)
    (book : ClosedBook_d M w P L) (vp : Qval_d M B R B Ω t P')
    (rand : Full_d pairs w P N O) (old : Forest.Regular_d M N O I J z)
    (ck : Check_d M b w k) (cl : Check_d M b L l)
    (cu : Check_d M b X u)
variable (tab : CoreTable_d pairs w P N I B R b k t l C G)
    (ff : fn h I D)
    (map : ∀ a Y, ent a Y h ↔ M.mem a I ∧ EventClosure_d M C S G a Y)
    (random : Full_d tar (ι w) P' A' T') (nat : (Ext).IsOmega (ι w))
variable (ground : BooleanZF.Cba_d pairs I J z) (data : CellPrice_d pairs w P N I J z g)
    (rows : RectRows_d pairs K D V F h g Q)
    (data' : CellPrice_d tar (ι w) P' A' K' H' z' g')
variable (top : ∀ p, M.mem p B → ent p b R)
    (ev : PoolEval_d M B b W r) (vr : Qval_d M B R B Ω r r')
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    {D₀ K₀ F₀ Q₀ G₀ R₀ z₀ σ τ U₀ : M.Domain}
variable (ng : Gname_d (M := M) B b G₀) (nr : Name_d M B r)
    (vy : Qval_d M B R B Ω G₀ Γ) {L' : (Ext).Domain}
    (vl : Qval_d M B R B Ω l L')

include Z ord onto in
theoremₛ select_forced {n : Nat} (φ : Formula 1 (n+1)) (closed : φ.FreeClosed)
    (ρ : Env M n) (named : ∀ i, Name_d M B (ρ.bound i))
    (possible : ∀ Ω, Generic_d M B R B Ω → ∀ η : Env (extension_l M zf B R B Ω) n,
      (∀ i, Qval_d M B R B Ω (ρ.bound i) (η.bound i)) → ∃ x, Formula.satisfies (η.push x) φ) :
    ∃ u, Name_d M B u ∧ ∀ p, M.mem p B → p ≠ B → Forces_d M B R B φ
      ⟨Surface.sp_cons u ρ.bound,fun _ => B⟩ p := by
  let χ : UnarySchema n := {code := closedₛ[closed] φ}
  obtain_dep ⟨u,nu,_,pick⟩ := maximum_l ord Z χ ρ named
  have eq : χ.code.erase = φ := Definitional.ClosedFormula.erase_of_open φ closed
  rw [eq] at pick
  refine ⟨u,nu,?_⟩
  intro p hp nz
  apply (forces_env_l Z.1 φ closed (ρ.push u) ⟨Surface.sp_cons u ρ.bound,fun _ => B⟩
    (Fin.cases rfl (fun _ => rfl)) p).mp
  apply (pick p hp nz).mp
  apply forces_countable_l ord zf enum onto (.existsE φ) closed ρ named hp nz
  intro Ω gs _ η vals
  exact (Formula.satisfies_exists_iff _ _).mpr (possible Ω gs η vals)

section
variable (M : Structure.{u})
set_predicate BookValue_d / bookValue_m (L w P) bound in M :=
  ⟪closedBook_sat_l(w,P,L)⟫
set_predicate BookName_d / bookName_m (B R k t l) in M :=
  ⟪name_sat_l(B,l) ∧ force_all_anchor_sat_l[⟨bookValue_m,bookValue_m_freeClosed⟩]
    (rowₛ[l,k,t],B,R,B)⟫
end

include Z ord onto in
theoremₛ book_name (nk : Name_d M B k) (nt : Name_d M B t) : ∃ l, BookName_d M B R k t l := by
  let ρ : Env M 2 := ⟨Surface.sp_cons k (Surface.sp_cons t (Fin.elim0)),fun _ => B⟩
  have named : ∀ i, Name_d M B (ρ.bound i) := Fin.cases nk (Fin.cases nt (fun i => i.elim0))
  obtain_dep ⟨l,nl,force⟩ := select_forced Z ord enum onto bookValue_m bookValue_m_freeClosed ρ named (by
    intro Ω gs η _
    have nz := preserves_zfc_l ord Z gs
    obtain_dep ⟨K,book⟩ := closed_book nz (η.bound 0) (η.bound 1)
    exact ⟨K,(bookValue_sat_l _ (η.push K)).mpr book⟩)
  exact ⟨l,nl,force⟩

include Z ord gen vp vl in
theoremₛ read_book (bn : BookName_d M B R k t l) {w' : (Ext).Domain}
    (vk : Qval_d M B R B Ω k w') : ClosedBook_d Ext w' P' L' := by
  let ρ : Env M 3 := ⟨Surface.sp_cons l (Surface.sp_cons k (Surface.sp_cons t (Fin.elim0))),fun _ => B⟩
  let η : Env (Ext) 3 := ⟨Surface.sp_cons L' (Surface.sp_cons w' (Surface.sp_cons P' (Fin.elim0))),fun _ => L'⟩
  have vals : ∀ i, Qval_d M B R B Ω (ρ.bound i) (η.bound i) := Fin.cases vl (Fin.cases vk (Fin.cases vp (fun i => i.elim0)))
  obtain_dep ⟨p,gp⟩ := gen.inhabited
  exact (bookValue_sat_l _ η).mp ((forcing_closed_truth_l zf ord gen bookValue_m
    bookValue_m_freeClosed ρ η vals).mp ⟨p,gp,bn.2 _ (gen.proper _ gp).1 (gen.proper _ gp).2⟩)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
