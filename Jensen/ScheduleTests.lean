import ScheduleTop

/-! # The seven witness tests and normalization

The numbers identifying operations are standard numerals in an
arbitrary ground. A cut can occur at a nonstandard integer. We
use only tests whose actual indices precede that cut. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U V B D W R s t r v X Y T j m n p q a b x y z w i k e f β d c u l α A C L N E F P Q h o G H J K O S γ δ η ξ  : M.Domain}
open YesMetaZFC.SetTheory.Internal

theoremₛ num_iff (Z : M.Models ZF) {d : Nat} (h : Num_d d n) (l : Nat) :
    Num_d l n ↔ l = d :=
  ⟨fun g => num_injective_l (ZF.modelsKP Z) g h,fun e => e.symm ▸ h⟩

theoremₛ test0 (Z : M.Models ZF) (h : Num_d 0 n) :
    Test_d n i x y k a b z ↔ M.mem z i ∧ z ≠ x ∧ z ≠ y := by
  simp [Test_d, Same_d, num_iff Z h]

theoremₛ test1 (Z : M.Models ZF) (h : Num_d 1 n) :
    Test_d n i x y k a b z ↔ M.mem z i ∧ M.mem x z := by
  simp [Test_d, Same_d, num_iff Z h]

theoremₛ test2 (Z : M.Models ZF) (h : Num_d 2 n) :
    Test_d n i x y k a b z ↔ M.mem z i ∧ KPair_d M z x y := by
  simp [Test_d, Same_d, num_iff Z h]

theoremₛ test3 (Z : M.Models ZF) (h : Num_d 3 n) :
    Test_d n i x y k a b z ↔ M.mem z i ∧ ∃ c, KPair_d M z c x := by
  simp [Test_d, Same_d, num_iff Z h]

theoremₛ test4 (Z : M.Models ZF) (h : Num_d 4 n) :
    Test_d n i x y k a b z ↔ ¬ (M.mem z y ↔ Rd_entry_d z x i) := by
  simp [Test_d, Same_d, num_iff Z h]

theoremₛ test5 (Z : M.Models ZF) (h : Num_d 5 n) :
    Test_d n i x y k a b z ↔ M.mem z x ∧ Rd_fiber_d i z y := by
  simp [Test_d, Same_d, num_iff Z h]

theoremₛ test6 (Z : M.Models ZF) (h : Num_d 6 n) :
    Test_d n i x y k a b z ↔ ¬ (Query_d i x y z ↔ Query_d k a b z) := by
  simp [Test_d, Same_d, num_iff Z h]

theoremₛ test_index (t : Test_d n i x y k a b z) :
    ∃ d : Nat, d < 7 ∧ Num_d d n := by
  rcases t with ⟨u,_⟩|⟨u,_⟩|⟨u,_⟩|⟨u,_⟩|⟨u,_⟩|⟨u,_⟩|⟨u,_⟩
  · exact ⟨0,by decide,u⟩
  · exact ⟨1,by decide,u⟩
  · exact ⟨2,by decide,u⟩
  · exact ⟨3,by decide,u⟩
  · exact ⟨4,by decide,u⟩
  · exact ⟨5,by decide,u⟩
  · exact ⟨6,by decide,u⟩

structure Access (Z : M.Models ZF) (U L X : M.Domain) (d : Nat) : Prop where
  tr : M.TransitiveSet U
  well : Order L U
  sub : M.MemberSubset X U
  run : ∀ {l n}, l < d → Num_d l n → Runs_d U L X n

variable {Z : M.Models ZF} {D₀ : Nat}

theoremₛ Prepared_d.access (h : Prepared_d U L X n) (Z : M.Models ZF)
    (tr : M.TransitiveSet U) (o : Order L U) (s : M.MemberSubset X U)
    (tag : Num_d D₀ n) : Access Z U L X D₀ :=
  ⟨tr,o,s,fun {_ _} lt a => h _ (num_lt_l Z.1 a tag lt)⟩

theoremₛ Prepared_d.all (h : Prepared_d U L X ω) (Z : M.Models ZF)
    (hw : M.IsOmega ω) (tr : M.TransitiveSet U) (o : Order L U)
    (s : M.MemberSubset X U) : Access Z U L X 8 :=
  ⟨tr,o,s,fun {_ _} _ a => h _ (num_mem_l Z.1 hw a)⟩

theoremₛ Access.witness (h : Access Z U L X D₀) {d : Nat} (lt : d < D₀)
    (ix : M.mem i X) (xx : M.mem x X) (yx : M.mem y X)
    (kx : M.mem k X) (ax : M.mem a X) (bx : M.mem b X)
    {P : M.Domain → Prop}
    (read : ∀ {n z}, Num_d d n → (Test_d n i x y k a b z ↔ P z))
    (zu : M.mem z U) (g : P z) : ∃ w, M.mem w X ∧ P w := by
  obtain ⟨n,t⟩ := num_exists_l (ZF.modelsKP Z) d
  obtain ⟨w,p⟩ := pick_ex Z h.well zu ((read t).mpr g)
  exact ⟨w,(h.run lt t) _ ix _ xx _ yx _ kx _ ax _ bx _ (.inl p),(read t).mp p.2.1⟩

theoremₛ Access.ternary (h : Access Z U L X D₀) {d : Nat} (lt : d < D₀)
    (ix : M.mem i X) (xx : M.mem x X) (yx : M.mem y X)
    {P : M.Domain → Prop}
    (read : ∀ {n z}, Num_d d n → (Test_d n i x y i x y z ↔ P z))
    (zu : M.mem z U) (g : P z) : ∃ w, M.mem w X ∧ P w :=
  h.witness lt ix xx yx ix xx yx read zu g

theoremₛ Access.normal (h : Access Z U L X D₀) (lt : 7 < D₀)
    (ix : M.mem i X) (xx : M.mem x X) (yx : M.mem y X)
    (r : Normal_d U L i x y a b c) : M.mem a X ∧ M.mem b X ∧ M.mem c X := by
  obtain ⟨n,t⟩ := num_exists_l (ZF.modelsKP Z) 7
  have f := fun z => (h.run lt t) _ ix _ xx _ yx _ ix _ xx _ yx z
  exact ⟨f a (.inr ⟨t,a,b,c,r,.inl rfl⟩),f b (.inr ⟨t,a,b,c,r,.inr (.inl rfl)⟩),
    f c (.inr ⟨t,a,b,c,r,.inr (.inr rfl)⟩)⟩


end InfinitaryCombinatorics.Jensen.Fine
