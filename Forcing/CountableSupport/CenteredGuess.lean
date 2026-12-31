import CenteredPieces
import StemAgreement
import SlalomBudget

/-! A σ-centered poset guesses every bounded real infinitely often. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Centered
open Bounding
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j o α β δ γ κ τ σ θ ν ρ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M

section
variable (M : Structure.{u})

private set_predicate Guess_d / guess_m (D V H a h J i y) in M :=
  ⟪∀ b, entry_sat_l(i,b,a) → y ∈ b ∧ ∀ k, entry_sat_l(i,k,h) →
    ∀ A, entry_sat_l(A,k,J) → ∀ p ∈ A, option_sat_l(D,V,H,i,b,y,p)⟫

set_predicate Correct_d / correct_m (w H a g n q) in M :=
  ⟪∃ i ∈ w, n ∈ i ∧ ∃ b y x, entry_sat_l(i,b,a) ∧ entry_sat_l(i,y,g) ∧
    mark_sat_l(H,i,x,q) ∧ (x ∉ b ∨ Formula.satisfies_extensionalEq_iff_eq(x,y))⟫
end

/-- Schedule every piece cofinally often. The guess at each
coordinate is chosen before the generic, from the bounded alphabet. -/
theoremₛ guess (hw : M.IsOmega w) (T : Table M w D V H)
    (cover : Sigma_d pairs w D V) (pos : Narrow.Positive_d pairs w a) :
    ∃ g, M.IsSetFunctionFromTo pairs g w w ∧ Lt_d M g a ∧
      ∀ n, M.mem n w → ∀ p, M.mem p D →
        ∃ r, M.mem r D ∧ ent r p V ∧ Correct_d M w H a g n r := by
  obtain_dep ⟨S,⟨J,map⟩,dense,all⟩ := cover
  obtain_dep ⟨h,fh,fibres⟩ := Stem.colors Z hw
  have ow := (hw.isOrdinal kp).transitive
  let ρ := ((((((Definable.nilEnv w).push D).push V).push H).push a).push h).push J
  let φ : BinarySchema 6 := {
    code := closedₛ guess_m (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i y : φ.denote ρ i y ↔ Guess_d M D V H a h J i y :=
    readₛ guess_sat_l M Z.1 ((ρ.push i).push y)
      (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨g,fg,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := w) (by
    intro i hi
    obtain_dep ⟨b,hb,ib⟩ := pos.1.2.2 i hi
    obtain_dep ⟨z,hz⟩ := pos.2 i b ib
    obtain_dep ⟨k,_,ik⟩ := fh.2.2 i hi
    by_cases ok : ∃ A, ent A k J
    · obtain_dep ⟨A,ak⟩ := ok
      obtain_dep ⟨y,hy,win⟩ := option Z hw T (all A (map.1.input_mem_of_pairMember ak)) hi hb hz
      refine ⟨y,ow b hb y hy,(rel i y).mpr ?_⟩
      intro c ic
      have eq := pos.1.1.2 i b c ib ic
      subst c
      refine ⟨hy,?_⟩
      intro l il B bl
      have eq := fh.1.2 i k l ik il
      subst l
      exact map.2 A B k ak bl ▸ win
    refine ⟨z,ow b hb z hz,(rel i z).mpr ?_⟩
    intro c ic
    have eq := pos.1.1.2 i b c ib ic
    subst c
    refine ⟨hz,?_⟩
    intro l il B bl
    exact (ok ⟨B,(fh.1.2 i k l ik il).symm ▸ bl⟩).elim)
  have good i y iy := (rel i y).mp (law i y iy)
  refine ⟨g,fg,fun i y b iy ib => (good i y iy b ib).1,?_⟩
  intro n hn p hp
  obtain_dep ⟨q,hq,qp,A,ha,qa⟩ := dense p hp
  obtain_dep ⟨k,hk,ak⟩ := map.1.2.2 A ha
  obtain_dep ⟨Y,inf,col⟩ := fibres k hk
  obtain_dep ⟨i,yi,ni⟩ := inf.2 n hn
  have hi := inf.1 i yi
  obtain_dep ⟨b,_,ib⟩ := pos.1.2.2 i hi
  obtain_dep ⟨y,_,iy⟩ := fg.2.2 i hi
  obtain_dep ⟨r,hr,rq,x,hit,ok⟩ := (good i y iy b ib).2 k (col i yi) A ak q qa
  exact ⟨r,hr,T.trans r q p hr hq hp rq qp,i,hi,ni,b,y,x,ib,iy,hit,ok⟩

/-- Uniform in all generics. The bound on the name is used only
in the generic in which the conclusion is read. -/
theoremₛ name_guess (hw : M.IsOmega w) (O : Cond_order_d M D V D)
    (cover : Sigma_d pairs w D V) (pos : Narrow.Positive_d pairs w a) (b t : M.Domain) :
    ∃ g, M.IsSetFunctionFromTo pairs g w w ∧ Lt_d M g a ∧
      ∀ U, Generic_d M D V D U → U b →
      let E := extension_l M zf D V D U
      ∀ (ez : E.Models ZFC) (e : M.Domain → E.Domain),
        (∀ a s, Check_d M b a s → Qval_d M D V D U s (e a)) →
        (∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) → Function.Injective e →
        ∀ f, Qval_d M D V D U t f → E.IsSetFunctionFromTo (pairing ez) f (e w) (e w) →
          Lt_d E f (e a) → Stem.Matches_d E (e w) (e g) f := by
  obtain_dep ⟨H,T,meaning⟩ := Bounding.name_table Z O w b t
  obtain_dep ⟨g,fg,lt,dense⟩ := guess Z hw T cover pos
  refine ⟨g,fg,lt,?_⟩
  intro U gen gb E ez e chk all inj f val ff bound j hj
  obtain ⟨n,hn,rfl⟩ := (all w j).mp hj
  let ρ := (((((Definable.nilEnv w).push w).push H).push a).push g).push n
  let φ : UnarySchema 5 := {
    code := closedₛ correct_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel q : φ.denote ρ q ↔ Correct_d M w H a g n q :=
    readₛ correct_sat_l M Z.1 (ρ.push q) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨q,gq,test⟩ := Mathias.meet Z gen φ ρ (by
    intro p hp
    obtain_dep ⟨r,hr,rp,good⟩ := dense n hn p hp
    exact ⟨r,hr,rp,(rel r).mpr good⟩)
  obtain_dep ⟨i,hi,ni,c,y,x,ic,iy,mark,win⟩ := (rel q).mp test
  have ix := meaning U gen gb ez e chk all inj f val ff q gq i x mark
  have edge := image_entry_iff_l e inj all (KP.exists_pair kp) ez.1
  have mem {l m} : E.mem (e l) (e m) ↔ M.mem l m := image_member_l e inj all
  have eq := win.resolve_left (fun no => no (mem.mp (bound _ _ _ ix ((edge _ _ _).mp ic))))
  subst x
  exact ⟨e i,mem.mpr hi,mem.mpr ni,e y,mem.mpr (fg.output_mem_of_pairMember iy),
    (edge _ _ _).mp iy,ix⟩

end Centered
end InfinitaryCombinatorics.CountableSupport
