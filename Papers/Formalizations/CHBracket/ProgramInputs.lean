import Formalizations.CHBracket.EmbeddingAlternatives

/-!
# Decoding internal assignments with a separation certificate

A slot either reads a variable directly or applies a fixed graph in
the source to that variable. The empty parameter means the first
case. A table may have many rows with the same key.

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

set_predicate Read_d / slotRead_m (a s x) in S :=
  ⟪link_sat_l(a,s,x) ∨ ((∀ z, ¬ z ∈ a) ∧ Formula.satisfies_extensionalEq_iff_eq(s,x))⟫

set_predicate Input_d / programInput_m (U F E w T) in S :=
  ⟪∀ i ∈ w, ∃ v ∈ F, ∃ a ∈ U,
    ∀ x ∈ U, ∀ f ∈ E, rd_entry0_sat_l(x,f,T) →
      ∃ s ∈ U, link_sat_l(v,x,s) ∧ ∀ y ∈ U, (Read_d(a,s,y) ↔ rd_entry0_sat_l(i,y,f))⟫

set_predicate ReadsMem_d / readsMem_m (a u b v) in S :=
  ⟪∃ x y, Read_d(a,u,x) ∧ Read_d(b,v,y) ∧ x ∈ y⟫

set_predicate ReadsEq_d / readsEq_m (a u b v) in S :=
  ⟪∃ x, Read_d(a,u,x) ∧ Read_d(b,v,x)⟫

namespace Tests
variable {C : Certificate S}

theorem read_iff (a s x : C.T) :
    Read_d (S := C.M) a s x ↔ Read_d (S := S) a.val s.val x.val := by
  have full (a : C.T) (b : S.Domain) :
      S.mem b a.val ↔ ∃ z : C.T, C.M.mem z a ∧ z.val = b :=
    ⟨fun m => ⟨⟨_,C.trans _ a.property _ m⟩,m,rfl⟩,fun ⟨_,m,e⟩ => e ▸ m⟩
  have link_iff : Link_d C.M a s x ↔ Link_d S a.val s.val x.val := by
    rw [link,link]
    let ρ : Env C.M 3 := ⟨![s,x,a],fun _ => a⟩
    exact (rd_entry0_sat_l C.ext ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
      ((delta0_image_l (M := C.M) Subtype.val (fun _ _ h => Subtype.ext h) full
        (rd_entry0_delta_l _ _ _) ρ).trans (rd_entry0_sat_l C.outer _ _ _ _))
  exact or_congr link_iff (and_congr
    ⟨fun h z m => h ⟨z,C.trans _ a.property _ m⟩ m,fun h z => h z.val⟩
    ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩)

structure IndexOf (C : Certificate S) (E T : S.Domain) where
  x : C.T
  f : S.Domain
  valid : S.mem f E
  row : Rd_entry_d x.val f T

theorem coordinate (input : Input_d (S := S) C.U C.F E w T) (t : S.mem i w) :
    ∃ (a : C.T) (u : IndexOf C E T → C.T), C.Maps IndexOf.x u ∧
      ∀ (l : IndexOf C E T) (y : C.T),
        Read_d (S := C.M) a (u l) y ↔ Rd_entry_d i y.val l.f := by
  obtain ⟨v,hv,a,ha,r⟩ := input i t
  have pick (l : IndexOf C E T) :
      ∃ s : C.T, Link_d S v l.x.val s.val ∧
        ∀ y : C.T, Read_d (S := C.M) ⟨a,ha⟩ s y ↔ Rd_entry_d i y.val l.f := by
    obtain ⟨s,u,g,d⟩ := r _ l.x.property _ l.valid l.row
    exact ⟨⟨s,u⟩,g,fun y => (read_iff _ _ _).trans (d _ y.property)⟩
  choose f h b using pick
  exact ⟨⟨a,ha⟩,f,⟨v,hv,h⟩,b⟩

end Tests

end Programs
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
