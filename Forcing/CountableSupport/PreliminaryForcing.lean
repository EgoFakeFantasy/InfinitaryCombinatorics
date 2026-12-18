import PreliminarySupply

/-! Forcing and truth for lower bounds plus two LCU families. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace DiagramCodes
open Matrix Submatrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}
local_alias "cut" => fun a => M.mem a B ∧ Ω a
local_alias "small" => extension_l M zf B R B (fun a => M.mem a B ∧ Ω a)
local_alias "large" => extension_l M zf D V D Ω

variable {A' B' R' V' C' D' P' Q' S' T' F' G' X' Y' N' : M.Domain}
variable (hE : Extensional M) (ψ : BinarySchema 1) in
set_predicate ForcesBand_d / forcesBand_m (D V b c N L α τ β) in M using hE, ψ :=
  ⟪∀ a n l s r t, check_sat_l(b,c,a) → check_sat_l(b,N,n) → check_sat_l(b,L,l) →
    check_sat_l(b,α,s) → check_sat_l(b,τ,r) → check_sat_l(b,β,t) →
    force_all_anchor_sat_l[⟨band_m ψ (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest,
      band_m_freeClosed ψ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl⟩] (rowₛ[t,r,s,l,n,a],D,V,D)⟫

variable (O : order D V D) (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
include O hb top

theoremₛ read_band {ψ : BinarySchema 1} (law : ForcesBand_d (M := M) ψ D V b c N L α τ β) :
    Throughout Z ψ b D V c N L α τ β := by
  intro H gen K e chk full inj ez
  obtain_dep ⟨a,ca,_⟩ := zf_check_l M zf hb c
  obtain_dep ⟨n,cn,_⟩ := zf_check_l M zf hb N
  obtain_dep ⟨l,cl,_⟩ := zf_check_l M zf hb L
  obtain_dep ⟨s,cs,_⟩ := zf_check_l M zf hb α
  obtain_dep ⟨r,cr,_⟩ := zf_check_l M zf hb τ
  obtain_dep ⟨t,ct,_⟩ := zf_check_l M zf hb β
  let ρ : Env M 6 := ⟨Surface.sp_cons t (Surface.sp_cons r (Surface.sp_cons s
    (Surface.sp_cons l (Surface.sp_cons n (Surface.sp_cons a Fin.elim0))))),fun _ => D⟩
  let ξ : Env K 6 := ⟨Surface.sp_cons (e β) (Surface.sp_cons (e τ) (Surface.sp_cons (e α)
    (Surface.sp_cons (e L) (Surface.sp_cons (e N) (Surface.sp_cons (e c) Fin.elim0))))),fun _ => e D⟩
  have sat := (forcing_closed_truth_l zf O gen
    (band_m ψ (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)
    (band_m_freeClosed ψ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl) ρ ξ
    (Fin.cases (chk β t ct) (Fin.cases (chk τ r cr) (Fin.cases (chk α s cs)
      (Fin.cases (chk L l cl) (Fin.cases (chk N n cn) (Fin.cases (chk c a ca)
        (fun i => Fin.elim0 i)))))))).mp
    ⟨b,at_top O hb top gen,law a n l s r t ca cn cl cs cr ct b hb (nz Z hb)⟩
  exact (band_sat_l (pairing ez) ψ ez.1 ξ (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest).mp sat

include Z in
theoremₛ force_band (enum : Nat → M.Domain) (surj : Function.Surjective enum)
    {ψ : BinarySchema 1} (all : Throughout Z ψ b D V c N L α τ β) :
    ForcesBand_d (M := M) ψ D V b c N L α τ β := by
  intro a n l s r t ca cn cl cs cr ct p hp ne
  have name {v t} (a : Check_d M b v t) := check_name_l M (check_range_l M zf) hb a
  let ρ : Env M 6 := ⟨Surface.sp_cons t (Surface.sp_cons r (Surface.sp_cons s
    (Surface.sp_cons l (Surface.sp_cons n (Surface.sp_cons a Fin.elim0))))),fun _ => D⟩
  apply forces_countable_l O zf enum surj
    (band_m ψ (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)
    (band_m_freeClosed ψ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl) ρ
    (Fin.cases (name ct) (Fin.cases (name cr) (Fin.cases (name cs)
      (Fin.cases (name cl) (Fin.cases (name cn) (Fin.cases (name ca)
        (fun i => Fin.elim0 i))))))) hp ne
  intro H gen gp ξ val
  have gb := gen.upward p b gp hb (top p hp)
  have ez := preserves_zfc_l O Z gen
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l O zf gen gb
  apply (band_sat_l (pairing ez) ψ ez.1 ξ (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest).mpr
  change Band_d _ ψ (ξ.bound 5) (ξ.bound 4) (ξ.bound 3) (ξ.bound 2) (ξ.bound 1) (ξ.bound 0)
  have ea : ξ.bound 5 = e c := qval_unique_l (val 5) (chk c a ca)
  have en : ξ.bound 4 = e N := qval_unique_l (val 4) (chk N n cn)
  have el : ξ.bound 3 = e L := qval_unique_l (val 3) (chk L l cl)
  have es : ξ.bound 2 = e α := qval_unique_l (val 2) (chk α s cs)
  have er : ξ.bound 1 = e τ := qval_unique_l (val 1) (chk τ r cr)
  have et : ξ.bound 0 = e β := qval_unique_l (val 0) (chk β t ct)
  rw [ea,en,el,es,er,et]
  exact all H gen e chk full inj ez

end DiagramCodes
end InfinitaryCombinatorics.CountableSupport
