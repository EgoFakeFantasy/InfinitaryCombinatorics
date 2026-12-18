import GuardrailKnaster
import FrechetPreservation
import MatrixLCU

/-! A cofinal set of obstructions to linear unboundedness contradicts Fréchet–Knaster. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail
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
open Bounding

variable (I₀ : kpair_convention_l.Interpretation M) in
/-- The fixed sequence, not merely its range, is to survive. -/
set_predicate Escapes_d / escapes_m (w κ f) in M using I₀ :=
  ⟪BaireRows_d(w,κ,f) ∧ ∀ y, Formula.satisfies_isFunctionFromTo_iff(y,w,w) →
    ∃ a ∈ κ, ∀ i ∈ κ, a ∈ i → ∀ g, entry_sat_l(i,g,f) → ¬ Values.eventually_sat_l(w,g,y)⟫

section
variable (M : Structure.{u})
set_predicate Obstacle_d / obstacle_m (w D V H f n j p) in M :=
  ⟪∃ g, entry_sat_l(j,g,f) ∧
    ∀ q ∈ D, entry_sat_l(q,p,V) → ¬ Frechet.beats_sat_l(w,H,g,n,q)⟫

set_predicate Past_d / past_m (w D V H f κ E n a) in M :=
  ⟪∀ j ∈ κ, a ∈ j → ∀ p ∈ E, ¬ Obstacle_d(w,D,V,H,f,n,j,p)⟫
end

/-- One linked piece of purported obstructions yields one ground
real eventually bounding all rows obstructed by its members. -/
theoremₛ bounded_obstacles (hw : M.IsOmega w) (T : Table M w D V H) (hn : M.mem n w)
    (rows : BaireRows_d pairs w κ f) (link : Frechet.Linked_d pairs w D V P) :
    ∃ h, func h w w ∧ ∀ j p, M.mem p P → Obstacle_d M w D V H f n j p →
      ∃ g, ent j g f ∧ Values.Eventually_d M w g h := by
  let ρ := ((((Definable.nilEnv w).push D).push V).push H).push P
  let φ : BinarySchema 4 := {
    code := closedₛ Frechet.ceiling_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i y : φ.denote ρ i y ↔ Frechet.Ceiling_d M D V H P i y :=
    readₛ Frechet.ceiling_sat_l M Z.1 ((ρ.push i).push y)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨h,fh,pick⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := w) (by
    intro i hi
    obtain_dep ⟨y,hy,ok⟩ := Frechet.ceiling Z T link hi
    exact ⟨y,hy,(rel i y).mpr ok⟩)
  refine ⟨h,fh,?_⟩
  rintro j p hp ⟨g,jg,no⟩
  refine ⟨g,jg,n,hn,?_⟩
  intro i hi ni x y ix iy
  have o := hw.isOrdinal kp
  have hx := (rows.2 j g jg).output_mem_of_pairMember ix
  rcases o.wellOrder.linear.compare x hx y (fh.output_mem_of_pairMember iy) with eq | xy | yx
  · exact Or.inl (Z.1.eq_of_same_members x y eq)
  · exact Or.inr xy
  obtain_dep ⟨q,hq,qp,z,zy,mark⟩ := (rel i y).mp (pick i y iy) p hp
  exact (no q hq qp ⟨i,hi,ni,x,ix,z,(o.mem hx).transitive y yx z zy,mark⟩).elim

theoremₛ cutoff (hw : M.IsOmega w) (T : Table M w D V H)
    (kn : Knaster_d pairs w κ D V E) (esc : Escapes_d pairs w κ f) (hn : M.mem n w) :
    ∃ a, M.mem a κ ∧ Past_d M w D V H f κ E n a := by
  obtainₛ A,cut := ⟪j ∈ κ | ∃ p ∈ E, Obstacle_d(w,D,V,H,f,n,j,p)⟫
  apply Classical.byContradiction
  intro no
  have co : Often_d M κ A := by
    refine ⟨fun j hj => ((cut j).mp hj).1,fun a ha => ?_⟩
    apply Classical.byContradiction
    intro none
    exact no ⟨a,ha,fun j hj aj p hp bad => none ⟨j,(cut j).mpr ⟨hj,p,hp,bad⟩,aj⟩⟩
  let ρ := ((((((Definable.nilEnv w).push w).push D).push V).push H).push f).push n
  let φ : BinarySchema 6 := {
    code := closedₛ obstacle_m (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel j p : φ.denote ρ j p ↔ Obstacle_d M w D V H f n j p :=
    readₛ obstacle_sat_l M Z.1 ((ρ.push j).push p)
      (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨g,fg,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := A) (Y := E) (by
    intro j hj
    obtain_dep ⟨p,hp,bad⟩ := ((cut j).mp hj).2
    exact ⟨p,hp,(rel j p).mpr bad⟩)
  obtain_dep ⟨B,P,ba,cb,link,hit⟩ := kn A g co fg
  obtain_dep ⟨h,fh,bound⟩ := bounded_obstacles Z hw T hn esc.1 link
  obtain_dep ⟨a,ha,after⟩ := esc.2 h fh
  obtain_dep ⟨j,hj,aj⟩ := cb.2 a ha
  obtain_dep ⟨p,_,jp⟩ := fg.2.2 j (ba j hj)
  obtain_dep ⟨u,ju,le⟩ := bound j p (hit j hj p jp) ((rel j p).mp (law j p jp))
  exact after j (cb.1 j hj) aj u ju le

end Guardrail
end InfinitaryCombinatorics.CountableSupport
