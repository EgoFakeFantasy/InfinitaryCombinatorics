import PredictionInitial

/-! A cofinal indexed relation of conditions has cofinally many active indices in some generic. Enumeration is only used to pass through the designated condition. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Prediction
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
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs
open FilterZF Stem.Limit
local_alias "mark" => Bounding.Mark_d M
local_alias "key" => Matrix.Triple_d M
local_alias "word" => Stem.Sequence pairs
open Escape
local_alias "says" => Escape.Says_d M
variable (M : Structure.{u}) in
set_predicate Bans_d / bans_m (κ D V f p a) in M :=
  ⟪∀ i ∈ κ, a ∈ i → ∀ r ∈ D, entry_sat_l(i,r,f) → ¬ cmp_sat_l(D,V,D,p,r)⟫

/-- A condition above which no extension excludes a whole tail.
Take a maximal antichain among conditions excluding some tail,
and bound the corresponding cutoffs by regularity. -/
theoremₛ persistent (target : Target_d pairs w κ) (O : order D V D)
    (cc : Ccc_d M pairs w D V D) (bad : Flood_d M κ D f) :
    ∃ r, M.mem r D ∧ ∀ q, M.mem q D → ent q r V → ∀ a, M.mem a κ → ¬ Bans_d M κ D V f q a := by
  obtainₛ T,cut := ⟪p ∈ D | ∃ a ∈ κ, Bans_d(κ,D,V,f,p,a)⟫
  obtain_dep ⟨X,sub,ant,maximal⟩ := antichain_subset_l Z O T
  let ρ := ((((Definable.nilEnv κ).push κ).push D).push V).push f
  let φ : BinarySchema 4 := {
    code := closedₛ bans_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel p a : φ.denote ρ p a ↔ Bans_d M κ D V f p a :=
    readₛ bans_sat_l M Z.1 ((ρ.push p).push a)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨g,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := X) (Y := κ) (by
    intro p hp
    obtain_dep ⟨_,a,ha,no⟩ := (cut p).mp (sub p hp)
    exact ⟨a,ha,(rel p a).mpr no⟩)
  obtain_dep ⟨u,hu,stop⟩ := bound_range Z target.1 target.2 (cc X ant) fn
  obtain_dep ⟨i,hi,ui,r,hr,ir⟩ := bad u hu
  refine ⟨r,hr,fun q hq qr a ha no => ?_⟩
  obtain_dep ⟨p,hp,s,sq,sp⟩ := maximal q ((cut q).mpr ⟨hq,a,ha,no⟩) hq (nz Z hq)
  obtain_dep ⟨l,_,pl⟩ := fn.2.2 p hp
  exact (rel p l).mp (law p l pl) i hi ((target.1.1.1.mem hi).transitive u ui l (stop p l pl))
    r hr ir ⟨s,⟨sq.1,sq.2.1,sp⟩,O.trans _ _ _ sq.1 hq hr sq.2.2 qr⟩

theoremₛ active (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (target : Target_d pairs w κ) (O : order D V D) (cc : Ccc_d M pairs w D V D)
    (bad : Flood_d M κ D f) :
    ∃ Ω, Generic_d M D V D Ω ∧ ∀ a, M.mem a κ →
      ∃ i, M.mem i κ ∧ M.mem a i ∧ ∃ p, Ω p ∧ ent i p f := by
  obtain_dep ⟨r,hr,pers⟩ := persistent Z target O cc bad
  obtain_dep ⟨G,gen,gr⟩ := internal_generic_l O enum onto hr (nz Z hr)
  refine ⟨G,gen,fun a ha => ?_⟩
  obtainₛ Y,cut := ⟪s ∈ D | ∃ i ∈ κ, a ∈ i ∧ ∃ p ∈ D,
    entry_sat_l(i,p,f) ∧ entry_sat_l(s,p,V)⟫
  obtain_dep ⟨s,gs,ys⟩ := gen.meets r gr Y (by
    intro q qr
    apply Classical.byContradiction
    intro no
    exact pers q qr.1 qr.2.2 a ha (fun i hi ai p hp ip ⟨s,sq,sp⟩ =>
      no ⟨s,sq,(cut s).mpr ⟨sq.1,i,hi,ai,p,hp,ip,sp⟩⟩))
  obtain_dep ⟨_,i,hi,ai,p,hp,ip,sp⟩ := (cut s).mp ys
  exact ⟨i,hi,ai,p,gen.upward _ _ gs hp sp,ip⟩

end Guardrail.Prediction
end InfinitaryCombinatorics.CountableSupport
