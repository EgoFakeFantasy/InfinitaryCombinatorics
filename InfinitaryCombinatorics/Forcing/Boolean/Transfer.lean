import InfinitaryCombinatorics.Forcing.Boolean.Graph
import YesMetaZFC.Model.Boolean.Project

/-! Agreement of the two presentations for every formula and assignment.
Quantifiers use representation up to Boolean equality, not literal
surjectivity of the map that unfolds a graph into a tree. -/

noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC.Model.Boolean BV_graph
open YesMetaZFC.SetTheory Definitional.Project
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {n s : Nat}

theorem inf_graph (P : Name B → B) (h : ∀ x, P x = P (decode (encode x))) :
    (⨅ x, P x) = ⨅ G : BV_name B, P (decode G) :=
  le_antisymm (le_iInf fun G => iInf_le P (decode G))
    (le_iInf fun x => (iInf_le _ (encode x)).trans_eq (h x).symm)

theorem sup_graph (P : Name B → B) (h : ∀ x, P x = P (decode (encode x))) :
    (⨆ x, P x) = ⨆ G : BV_name B, P (decode G) :=
  le_antisymm (iSup_le fun x => (h x).le.trans (le_iSup (fun G => P (decode G)) (encode x)))
    (iSup_le fun G => le_iSup P (decode G))

theorem mem_encode (x y : Name B) : Name.mem x y = Name.mem (decode (encode x)) y := by
  have h := Name.mem_left x (decode (encode x)) y
  have k := Name.mem_left (decode (encode x)) x y
  rw [Name.symm (decode (encode x)) x] at k
  rw [represented, top_inf_eq] at h k
  exact le_antisymm k h

theorem subset_graph (G H : BV_name B) :
    (⨅ x, Name.mem x (decode G) ⇨ Name.mem x (decode H)) = BV_graph.subset (algebra B) G H := by
  rw [inf_graph _ (fun x => by rw [← mem_encode, ← mem_encode]), BV_graph.subset, algebra_inf]
  simp only [decode_mem]
  rfl

def readEnv (ρ : BV_project.Env (algebra B) n) : Assignment B n :=
  ⟨fun i => decode (ρ.bound i), fun i => decode (ρ.free i)⟩

theorem readTerm (ρ : BV_project.Env (algebra B) n) (t : Term n) :
    term (readEnv ρ) t = decode (Definitional.Term.eval ρ t) := by
  cases t <;> rfl

theorem readPush (ρ : BV_project.Env (algebra B) n) (G : BV_name B) :
    (readEnv ρ).push (decode G) = readEnv (ρ.push G) := by
  unfold Assignment.push readEnv
  apply congrArg₂ Assignment.mk _ rfl
  funext i
  cases i using Fin.cases <;> rfl

theorem encode_body (p : Formula s (n+1)) (ρ : Assignment B n) (x : Name B) :
    value (ρ.push x) p = value (ρ.push (decode (encode x))) p := by
  have h : Agree ⊤ (ρ.push x) (ρ.push (decode (encode x))) := by
    constructor
    · intro i
      cases i using Fin.cases with
      | zero => exact (represented x).ge
      | succ i => exact (Name.refl (ρ.bound i)).ge
    · intro i
      exact (Name.refl (ρ.free i)).ge
  simpa only [top_inf_eq] using subst_value p h

theorem graph_value (p : Formula s n) (ρ : BV_project.Env (algebra B) n) :
    value (readEnv ρ) p = BV_project.value (algebra B) p ρ := by
  induction p with
  | falsum => rfl
  | truth => exact algebra_top.symm
  | mem x y => rw [value, BV_project.value, readTerm, readTerm]; exact decode_mem _ _
  | atom sym _ ts =>
    cases sym with
    | extensionalEq => rw [value, BV_project.value, readTerm, readTerm]; exact decode_eq _ _
    | subset => rw [value, BV_project.value, readTerm, readTerm]; exact subset_graph _ _
  | neg p ih =>
    rw [value, BV_project.value, ih]
    exact (himp_bot (a := _)).symm
  | conj p q hp hq => rw [value, BV_project.value, hp, hq]; rfl
  | disj p q hp hq =>
    rw [value, BV_project.value, hp, hq]
    unfold BA_alg.join BA_alg.neg algebra
    simp only [himp_bot, compl_inf, compl_compl]
  | imp p q hp hq => rw [value, BV_project.value, hp, hq]; rfl
  | iff p q hp hq => rw [value, BV_project.value, hp, hq]; rfl
  | forallE p ih =>
    rw [value, inf_graph _ (encode_body p _), BV_project.value, algebra_inf]
    simp only [readPush, ih]
    rfl
  | existsE p ih =>
    rw [value, sup_graph _ (encode_body p _), BV_project.value, algebra_sup]
    simp only [readPush, ih]
    rfl

end InfinitaryCombinatorics.Forcing.Boolean
