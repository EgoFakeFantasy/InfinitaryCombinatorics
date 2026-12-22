import Formalizations.UniversalNull.RandomTraceFamily

/-! The first forcing preserves the clopen trace presentation. The
new evaluation ranges over all new reals, even for old events. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

variable {A B C E F G H I J K L S U W Y v u z : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs

open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
variable {N O e o : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open Guardrail.Prediction
open YesMetaZFC.SetTheory.Internal

section
variable (K₀ : kpair_convention_l.Interpretation M)
set_predicate TraceBook_d / traceBook_m (w Q C) in M using K₀ :=
  ⟪traceLaw_sat_l(w,Q) ∧ ∀ X ∈ C, CantorMass.clopen_sat_l(w,Q,X)⟫

set_predicate ForcedTrace_d / forcedTrace_m () bound in M using K₀ :=
  ⟪∀ w P B R b, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    cond_order_sat_l(B,R,B) → b ∈ B → (∀ p ∈ B, entry_sat_l(p,b,R)) →
    ∃ C k l m, (∀ X, X ∈ C ↔ CantorMass.clopen_sat_l(w,P,X)) ∧
    check_sat_l(b,w,k) ∧ check_sat_l(b,P,l) ∧ check_sat_l(b,C,m) ∧
    force_all_anchor_sat_l[⟨traceBook_m (.bound 2) (.bound 1) .newest,
      traceBook_m_freeClosed _ _ _ rfl rfl rfl⟩] (rowₛ[m,l,k],B,R,B)⟫
end

theoremₛ check_clopen {N₀ : Structure.{u}} (ι : M.Domain → N₀.Domain)
    (inj : Function.Injective ι) (all : ∀ q v, N₀.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
    (cl : Clopen_d M w P X) : Clopen_d N₀ (ι w) (ι P) (ι X) := by
  have mem {x y} : N₀.mem (ι x) (ι y) ↔ M.mem x y := image_member_l ι inj all
  obtain_dep ⟨n,hn,dec⟩ := cl.2
  refine ⟨?_,ι n,mem.mpr hn,?_⟩
  · intro x hx
    obtain_dep ⟨a,ha,rfl⟩ := (all X x).mp hx
    exact mem.mpr (cl.1 a ha)
  intro x hx y hy eq
  obtain_dep ⟨a,ha,rfl⟩ := (all X x).mp hx
  obtain_dep ⟨b,hb,rfl⟩ := (all P y).mp hy
  exact mem.mpr (dec a ha b hb (fun i hi =>
    mem.symm.trans ((eq (ι i) (mem.mpr hi)).trans mem)))

include Z in
theoremₛ forced_trace (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    ForcedTrace_d (M := M) := by
  intro w P B R b hw py ord hb top
  obtainₛ C,cut := ⟪X ∈ 𝒫(P) | CantorMass.clopen_sat_l(w,P,X)⟫
  have book X : M.mem X C ↔ Clopen_d M w P X :=
    (cut X).trans ⟨And.right,fun h => ⟨h.1,h⟩⟩
  obtain_dep ⟨k,ck,nk,_⟩ := zf_check_l M zf hb w
  obtain_dep ⟨l,cl,nl,_⟩ := zf_check_l M zf hb P
  obtain_dep ⟨m,cm,nm,_⟩ := zf_check_l M zf hb C
  refine ⟨C,k,l,m,book,ck,cl,cm,?_⟩
  intro p hp ne
  let ρ : Env M 3 := ⟨Surface.sp_cons m (Surface.sp_cons l (Surface.sp_cons k Fin.elim0)),fun _ => B⟩
  have names : ∀ i, Name_d M B (ρ.bound i) := Fin.cases nm (Fin.cases nl (Fin.cases nk (fun i => Fin.elim0 i)))
  apply forces_countable_l ord zf enum onto (traceBook_m (.bound 2) (.bound 1) .newest)
    (traceBook_m_freeClosed _ _ _ rfl rfl rfl) ρ names hp ne
  intro Ω gen gp ξ val
  have gb := gen.upward p b gp hb (top p hp)
  obtain_dep ⟨ι,chk,full,inj⟩ := check_map_l ord zf gen gb
  have ez := preserves_zfc_l ord Z gen
  let N := extension_l M zf B R B Ω
  let pair := kpair_interpretation_l N ez.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
  apply (traceBook_sat_l pair ez.1 ξ (.bound 2) (.bound 1) .newest).mpr
  change TraceBook_d pair (ξ.bound 2) (ξ.bound 1) (ξ.bound 0)
  have ew : ξ.bound 2 = ι w := qval_unique_l (val 2) (chk w k ck)
  have ep : ξ.bound 1 = ι P := qval_unique_l (val 1) (chk P l cl)
  have ec : ξ.bound 0 = ι C := qval_unique_l (val 0) (chk C m cm)
  rw [ew,ep,ec]
  refine ⟨checked_law Z ez ι inj full hw py,?_⟩
  intro X hx
  obtain_dep ⟨a,ha,rfl⟩ := (full C X).mp hx
  exact check_clopen ι inj full ((book a).mp ha)

def forcedTrace : Sentence := ⟨forcedTrace_m,forcedTrace_m_freeClosed⟩

theoremₛ derives_forcedTrace : Derives ZFC forcedTrace := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (forcedTrace_sat_l z.1 η).mpr (forced_trace z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
