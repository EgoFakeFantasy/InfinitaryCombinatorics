import Formalizations.CHBracket.ProgramAtoms
import Formalizations.CHBracket.RelativeTables

/-!
# Extending a table by one bound variable

Pair each original key with a possible witness. Shifting a slot
retains the old coordinates. The head projection reads the new one.

Haoxuan Ye
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Programs
open YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport (pairing)
variable {S : Structure.{1}} {κ U D V J w A B R F E H T P L K I₀ G Q Z₀ N a b c d e g h i j k m n p q r s t x y z : S.Domain}

namespace Tests
variable {C : Certificate S}

def Update (I : kpair_convention_l.Interpretation S) (U E T i P : S.Domain) :=
  ∀ u g, Rd_entry_d u g P ↔ S.mem u U ∧ S.mem g E ∧
    ∃ y, S.mem y U ∧ ∃ x, S.mem x U ∧ KPair_d S u y x ∧
      ∃ f, S.mem f E ∧ Rd_entry_d x f T ∧ Senv_update_d I f i y g

theorem update (Z : S.Models ZFC) (U E T i : S.Domain) :
    ∃ P, Update (pairing Z) U E T i P := by
  have zf := ZFC.models_zf_l Z
  have kp := ZF.modelsKP zf
  let I := pairing Z
  obtain ⟨B,b⟩ := KP.kprod_exists_l kp U E
  obtainₛ P, t := ⟪v ∈ B | ∃ u g, kpair0_sat_l(v,u,g) ∧
    ∃ y ∈ U, ∃ x ∈ U, kpair0_sat_l(u,y,x) ∧
      ∃ f ∈ E, rd_entry0_sat_l(x,f,T) ∧ senv_update_sat_l(f,i,y,g)⟫ using I
  exact ⟨P,(cut_table kp (A := U) (B := E) (P := B) b t).2⟩

theorem update_input (Z : S.Models ZFC) (kp : C.M.Models KP)
    (h : Input_d (S := S) C.U C.F E w T) (up : Update (pairing Z) C.U E T i P) :
    Input_d (S := S) C.U C.F E w P := by
  intro j m
  by_cases e : j = i
  · subst j
    obtain ⟨o,r⟩ := KP.exists_empty kp
    have empty z (t : S.mem z o.val) := r ⟨_,C.trans _ o.property _ t⟩ t
    obtain ⟨v,hv,a⟩ := C.slots.2.2.1
    refine ⟨v,hv,o.val,o.property,fun u _ g _ l => ?_⟩
    obtain ⟨_,_,y,hy,x,hx,k,_,_,_,s⟩ := (up u g).mp l
    obtain ⟨u',k',d⟩ := a y hy x hx
    obtain rfl := kpair_unique_l S C.outer k k'
    refine ⟨y,hy,d,fun z _ => ?_⟩
    constructor
    · rintro (⟨b,t,_⟩ | ⟨_,rfl⟩)
      · exact (empty _ t).elim
      exact (s.2 i _).mpr (.inl ⟨rfl,rfl⟩)
    intro p
    rcases (s.2 i z).mp p with t | t
    · exact .inr ⟨empty,t.2.symm⟩
    exact (t.1 rfl).elim
  obtain ⟨v,hv,a,b,h⟩ := h j m
  obtain ⟨q,hq,d⟩ := C.slots.2.2.2 _ hv
  refine ⟨q,hq,a,b,fun u _ g _ l => ?_⟩
  obtain ⟨_,_,y,hy,x,hx,k,f,hf,t,s⟩ := (up u g).mp l
  obtain ⟨z,r,p,b⟩ := h _ hx _ hf t
  obtain ⟨u',k',d⟩ := d y hy x hx z r p
  obtain rfl := kpair_unique_l S C.outer k k'
  refine ⟨z,r,d,fun n hn => (b n hn).trans ?_⟩
  exact ⟨fun v => (s.2 _ _).mpr (.inr ⟨e,v⟩),
    fun v => ((s.2 _ _).mp v).elim (fun h => (e h.1).elim) And.right⟩

def Test (C : Certificate S) (E T : S.Domain) (p : S.Domain → Prop) : Prop :=
  C.TestSet (IndexOf.x (C := C) (E := E) (T := T)) (fun l => p l.f)

theorem update_test (Z : S.Models ZFC) (space : S.IsFunctionSpace (pairing Z) E w C.U)
    (up : Update (pairing Z) C.U E T i P) (hi : S.mem i w)
    {p : S.Domain → Prop} (t : Test C E P p) :
    ∃ B, S.mem B C.D ∧ ∀ x, S.mem x C.U → ∀ f, S.mem f E → Rd_entry_d x f T →
      ∀ y, S.mem y C.U → (Link_d S B y x ↔
        ∃ g, Senv_update_d (pairing Z) f i y g ∧ p g) := by
  obtain ⟨B,hB,b⟩ := t
  refine ⟨B,hB,fun x hx f hf l y hy => ?_⟩
  let u := C.node ⟨y,hy⟩ ⟨x,hx⟩
  have spec g (s : Senv_update_d (pairing Z) f i y g) :
      Link_d S B y x ↔ p g := by
    have m := (space g).mpr (s.function_l _ ((space _).mp hf) hi hy)
    have e := (up u.val g).mpr ⟨u.property,m,y,hy,x,hx,C.code _ _,f,hf,l,s⟩
    exact (C.edge B ⟨_,hy⟩ ⟨_,hx⟩).trans (b ⟨u,g,m,e⟩)
  obtain ⟨g,s,_⟩ := senv_update_exists_l _ (ZFC.models_zf_l Z) ((space _).mp hf) hi hy
  exact ⟨fun v => ⟨g,s,(spec _ s).mp v⟩,fun ⟨a,d,t⟩ => (spec a d).mpr t⟩

end Tests

end Programs
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
