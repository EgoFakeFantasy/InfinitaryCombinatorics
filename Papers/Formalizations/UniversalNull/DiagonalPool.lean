import Formalizations.UniversalNull.DiagonalFibre

/-! Realize both directions of the fibre automorphism without changing the
first condition. Representatives in the bounded pool need not be unique. -/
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

variable {A' T' t' s' q' : M.Domain}
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
  (ord : Cond_order_d M B R B)
local_alias "Ext" => extension_l M zf B R B

variable (top : ∀ p, M.mem p B → ent p b R) (names : FactorNames_d M B R A T t)
    (pool : Name_pool_d M B A t W) (step : Two_step_d M B R B b A T W C S)
    (aut : Aut_d M B R B g) (motion : FibreAut_d M B R A T H)

variable (na : Name_d M B A) (nt : Name_d M B T)

include Z enum onto ord na nt top step pool motion

theoremₛ image_in_pool_of_names (hp : M.mem p B) (ns : Name_d M B s)
    (mem : Mem_force_d M B R B p s A) :
    ∃ u x, KPair_d M x p u ∧ M.mem x C ∧ Rel_force_d M B R B H p s u := by
  let ρ : Env M 3 := ⟨Surface.sp_cons s (Surface.sp_cons H (Surface.sp_cons A Fin.elim0)),fun _ => B⟩
  let φ : UnarySchema 3 := { code := closedₛ rel_at_m (.bound 1) .newest (.bound 2) }
  have env : ∀ i, Name_d M B (ρ.bound i) :=
    Fin.cases ns (Fin.cases motion.1 (Fin.cases na (fun i => Fin.elim0 i)))
  have ne := Insertion.proper Z hp
  have ex : Forces_d M B R B
      (.existsE (.conj (.mem .newest (Term.bound (2 : Fin 3)).weaken) φ.code.erase)) ρ p := by
    apply forces_countable_l ord zf enum onto
      (.existsE (.conj (.mem .newest (Term.bound (2 : Fin 3)).weaken) φ.code.erase))
      ⟨⟨rfl,rfl⟩,φ.code.closed⟩ ρ env hp ne
    intro Ω gen gp η val
    obtain_dep ⟨_,vt⟩ := name_value_l (R := R) (z := B) (U := Ω) nt
    have act := aut_value Z ord motion gen (val 2) vt (val 1)
    have ha := (qval_mem_forcing_l ord zf gen (val 0) (val 2)).mp ⟨p,gp,mem⟩
    obtain_dep ⟨y,edge⟩ := act.total _ ha
    exact ⟨y,(act.domain _ _ edge).2,(rel_at_sat_l (preserves_zfc_l ord Z gen).1 (η.push y)
      (.bound 1) .newest (.bound 2)).mpr edge⟩
  obtain_dep ⟨u,x,_,key,hx,ok⟩ := two_step_witness_l ord Z φ ρ 2 env step pool
    (p := p) ⟨hp,ne,top p hp⟩ ex
  exact ⟨u,x,key,hx,(force_rel_at_l M Z.1 (ρ.push u) p (.bound 1) .newest (.bound 2)).mp ok⟩

theoremₛ preimage_in_pool_of_names (hp : M.mem p B) (ns : Name_d M B s)
    (mem : Mem_force_d M B R B p s A) :
    ∃ u x, KPair_d M x p u ∧ M.mem x C ∧ Rel_force_d M B R B H p u s := by
  let ρ : Env M 3 := ⟨Surface.sp_cons s (Surface.sp_cons H (Surface.sp_cons A Fin.elim0)),fun _ => B⟩
  let φ : UnarySchema 3 := { code := closedₛ rel_at_m .newest (.bound 1) (.bound 2) }
  have env : ∀ i, Name_d M B (ρ.bound i) :=
    Fin.cases ns (Fin.cases motion.1 (Fin.cases na (fun i => Fin.elim0 i)))
  have ne := Insertion.proper Z hp
  have ex : Forces_d M B R B
      (.existsE (.conj (.mem .newest (Term.bound (2 : Fin 3)).weaken) φ.code.erase)) ρ p := by
    apply forces_countable_l ord zf enum onto
      (.existsE (.conj (.mem .newest (Term.bound (2 : Fin 3)).weaken) φ.code.erase))
      ⟨⟨rfl,rfl⟩,φ.code.closed⟩ ρ env hp ne
    intro Ω gen gp η val
    obtain_dep ⟨_,vt⟩ := name_value_l (R := R) (z := B) (U := Ω) nt
    have act := aut_value Z ord motion gen (val 2) vt (val 1)
    have ha := (qval_mem_forcing_l ord zf gen (val 0) (val 2)).mp ⟨p,gp,mem⟩
    obtain_dep ⟨y,edge⟩ := act.onto _ ha
    exact ⟨y,(act.domain _ _ edge).1,(rel_at_sat_l (preserves_zfc_l ord Z gen).1 (η.push y)
      .newest (.bound 1) (.bound 2)).mpr edge⟩
  obtain_dep ⟨u,x,_,key,hx,ok⟩ := two_step_witness_l ord Z φ ρ 2 env step pool
    (p := p) ⟨hp,ne,top p hp⟩ ex
  exact ⟨u,x,key,hx,(force_rel_at_l M Z.1 (ρ.push u) p .newest (.bound 1) (.bound 2)).mp ok⟩

omit na nt in
include names in
theoremₛ image_in_pool (hp : M.mem p B) (ns : Name_d M B s)
    (mem : Mem_force_d M B R B p s A) :
    ∃ u x, KPair_d M x p u ∧ M.mem x C ∧ Rel_force_d M B R B H p s u :=
  image_in_pool_of_names Z enum onto ord top pool step motion names.1 names.2.1 hp ns mem

omit na nt in
include names in
theoremₛ preimage_in_pool (hp : M.mem p B) (ns : Name_d M B s)
    (mem : Mem_force_d M B R B p s A) :
    ∃ u x, KPair_d M x p u ∧ M.mem x C ∧ Rel_force_d M B R B H p u s :=
  preimage_in_pool_of_names Z enum onto ord top pool step motion names.1 names.2.1 hp ns mem

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
