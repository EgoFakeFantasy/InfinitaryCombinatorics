import HullMaximum

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient

open YesMetaZFC.SetTheory.Internal

variable {ω χ H N P F α B R b a : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B U

def PairClosed (M : Structure.{u}) (P : M.Domain) : Prop :=
  ∀ x y p, M.mem x P → M.mem y P → KPair_d M p x y → M.mem p P

/-- The permissible ground parameters for witnesses. -/
def Inside (M : Structure.{u}) (P N a : M.Domain) : Prop := M.mem a P ∧ M.mem a N

theorem Inside.pair (hull : Hsub_d pairs ω χ H N) (closed : PairClosed M P)
    {a b p} (ha : Inside M P N a) (hb : Inside M P N b) (pair : KPair_d M p a b) :
    Inside M P N p := ⟨closed a b p ha.1 hb.1 pair, hull_pair Z hull ha.2 hb.2 pair⟩

def Chooser (φ : UnarySchema 2) (P b F : M.Domain) : Prop :=
  Selects pairs P F (MaxName_d (n := 0) φ (Definable.nilEnv b) b)

/-- Skolem choice with a ground parameter and the canonical generic.
A single selector chosen in the ground handles all rows coded in P.
No transitivity or standardness of the ground model is used. -/
theorem hull_witness {φ : UnarySchema 2} (hull : Hsub_d pairs ω χ H N)
    (closed : PairClosed M P) (sel : Chooser Z φ P b F) (fn : M.mem F N)
    (row : Row_stage_d M α B R b) (gen : Generic_d M B R B U)
    (hb : Inside M P N B) (hr : Inside M P N R) (ha : Inside M P N a)
    (e : M.Domain → (later).Domain)
    (chk : ∀ x s, Check_d M b x s → Qval_d M B R B U s (e x))
    {G : (later).Domain} (filter : ∀ y, y ∈ G ↔ ∃ x, U x ∧ e x = y)
    (rel : (later).Domain → Prop)
    (law : ∀ y, φ.denote (((Definable.nilEnv G).push (e a)).push G) y ↔ rel y)
    (existsY : ∃ y, rel y) : ∃ y, Ng_mem_d M B R B U N y ∧ rel y := by
  obtain_dep ⟨l, code⟩ := (pairs).total B R
  obtain_dep ⟨x, key⟩ := (pairs).total l a
  have xi := Inside.pair Z hull closed (Inside.pair Z hull closed hb hr code) ha key
  obtain_dep ⟨t, tn, good⟩ := Selects.lookup Z sel hull fn xi.2 xi.1
  obtain_dep ⟨w, g, cw, gn, nt, maxT⟩ :=
    (max_spec φ Z.1 _ b x t).mp good l a B R key code row.base row.order
  obtain_dep ⟨g', gv⟩ := name_value_l (R := R) (z := B) (U := U) gn.1
  have eq : g' = G := (extension_ext_l row.order zf gen).eq_of_same_members _ _
    (fun y => (gname_value_l zf row.order gen gn gv e chk y).trans (filter y).symm)
  subst g'
  let ρ := ((Definable.nilEnv b).push w).push g
  let η := ((Definable.nilEnv G).push (e a)).push G
  have val : ∀ i, Qval_d M B R B U (ρ.bound i) (η.bound i) :=
    Fin.cases gv (Fin.cases (chk a w cw) (fun i => Fin.elim0 i))
  obtain_dep ⟨y, hy⟩ := existsY
  have sat : Formula.satisfies η (.existsE φ.code.erase) := by
    rw [Formula.satisfies_exists_iff]
    exact ⟨y, (UnarySchema.denote_iff φ η y).mp ((law y).mpr hy)⟩
  obtain_dep ⟨p, gp, hp⟩ := (forcing_closed_truth_l zf row.order gen (.existsE φ.code.erase) φ.code.closed ρ η val).mpr sat
  obtain_dep ⟨z, tv⟩ := name_value_l (R := R) (z := B) (U := U) nt
  refine ⟨z, ⟨t, tn, tv⟩, (law z).mp ((UnarySchema.denote_iff φ η z).mpr ?_)⟩
  exact (forcing_closed_truth_l zf row.order gen φ.code.erase φ.code.closed
    (ρ.push t) (η.push z) (Fin.cases tv val)).mp ⟨p, gp, maxT p (gen.proper p gp).1 hp⟩

end RowQuotient

end InfinitaryCombinatorics.CountableSupport
