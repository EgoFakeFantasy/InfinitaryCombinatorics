import GuardrailObstacle

/-! Uniform cutoff for an arbitrary name for a Baire real. -/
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
open Bounding Frechet

theoremₛ tail_test (hw : M.IsOmega w) (t : Target_d pairs w κ)
    (dense : Dense_set_d M D V D E) (kn : Knaster_d pairs w κ D V E)
    (esc : Escapes_d pairs w κ f) (T : Table M w D V H) :
    ∃ a, M.mem a κ ∧ ∀ j, M.mem j κ → M.mem a j → ∀ g, ent j g f →
      ∀ n, M.mem n w → ∀ p, M.mem p D → ∃ q, M.mem q D ∧ ent q p V ∧ Beats_d M w H g n q := by
  let ρ := (((((((Definable.nilEnv w).push w).push D).push V).push H).push f).push κ).push E
  let φ : BinarySchema 7 := {
    code := closedₛ past_m (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel n a : φ.denote ρ n a ↔ Past_d M w D V H f κ E n a :=
    readₛ past_sat_l M Z.1 ((ρ.push n).push a)
      (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨s,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := κ) (by
    intro n hn
    obtain_dep ⟨a,ha,pa⟩ := cutoff Z hw T kn esc hn
    exact ⟨a,ha,(rel n a).mpr pa⟩)
  obtain_dep ⟨a,ha,stop⟩ := bound_range Z t.1 t.2 (reflexive_size Z w) fn
  refine ⟨a,ha,?_⟩
  intro j hj aj g jg n hn p hp
  obtain_dep ⟨i,_,ni⟩ := fn.2.2 n hn
  obtain_dep ⟨r,⟨hr,_,rp⟩,re⟩ := dense.2 p hp (nz Z hp)
  apply Classical.byContradiction
  intro no
  exact (rel n i).mp (law n i ni) j hj ((t.1.1.1.mem hj).transitive a aj i (stop n i ni))
    r re ⟨g,jg,fun q hq qr win => no ⟨q,hq,T.trans q r p hq hr hp qr rp,win⟩⟩

/-- A single cutoff for a name works in all generics in which it
denotes a function, including names total only below a condition. -/
theoremₛ name_tail (hw : M.IsOmega w) (t : Target_d pairs w κ)
    (O : order D V D) (dense : Dense_set_d M D V D E)
    (kn : Knaster_d pairs w κ D V E) (esc : Escapes_d pairs w κ f) (b s : M.Domain) :
    ∃ a, M.mem a κ ∧ ∀ j, M.mem j κ → M.mem a j → ∀ g, ent j g f →
      ∀ U, Generic_d M D V D U → U b →
      let K := extension_l M zf D V D U
      ∀ (ez : K.Models ZFC) (e : M.Domain → K.Domain),
        (∀ a r, Check_d M b a r → Qval_d M D V D U r (e a)) →
        (∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) → Function.Injective e →
        ∀ y, Qval_d M D V D U s y → K.IsSetFunctionFromTo (pairing ez) y (e w) (e w) →
          ¬ Values.Eventually_d K (e w) (e g) y := by
  obtain_dep ⟨H,T,meaning⟩ := Bounding.name_table Z O w b s
  obtain_dep ⟨a,ha,win⟩ := tail_test Z hw t dense kn esc T
  refine ⟨a,ha,?_⟩
  rintro j hj aj g jg U gen gb K ez e chk full inj y val fy ⟨n,hn,bound⟩
  obtain ⟨k,hk,rfl⟩ := (full w n).mp hn
  have fg := esc.1.2 j g jg
  let η := ((((Definable.nilEnv H).push w).push H).push g).push k
  let φ : UnarySchema 4 := {
    code := closedₛ beats_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel q : φ.denote η q ↔ Beats_d M w H g k q :=
    readₛ beats_sat_l M Z.1 (η.push q) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨q,gq,test⟩ := Mathias.meet Z gen φ η (by
    intro p hp
    obtain_dep ⟨q,hq,qp,hit⟩ := win j hj aj g jg k hk p hp
    exact ⟨q,hq,qp,(rel q).mpr hit⟩)
  obtain_dep ⟨i,hi,ki,u,iu,x,xu,mark⟩ := (rel q).mp test
  have ix := meaning U gen gb ez e chk full inj y val fy q gq i x mark
  have mem {a c} : K.mem (e a) (e c) ↔ M.mem a c := image_member_l e inj full
  rcases bound _ (mem.mpr hi) (mem.mpr ki) _ _
      ((image_entry_iff_l e inj full (KP.exists_pair kp) ez.1 _ _ _).mp iu) ix with eq | ux
  · exact KP.mem_irrefl_d kp x (inj eq ▸ xu)
  exact KP.mem_irrefl_d kp u (((hw.isOrdinal kp).mem (fg.output_mem_of_pairMember iu)).transitive
    x xu u (mem.mp ux))

end Guardrail
end InfinitaryCombinatorics.CountableSupport
