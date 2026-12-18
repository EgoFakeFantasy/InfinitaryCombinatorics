import SquareCompression

/-! # Truncation and undefined rows

A global row can meet κ. Before compression, discard everything at or
below κ. A missing row at countable cofinality is filled only when no
upper row prescribes it. In particular cofinality ω alone is never a
reason to replace an existing trace. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Square
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
variable {ω κ θ G b B C a A D : M.Domain}

theoremₛ short_subset (Z : M.Models ZF) (short : Short κ B)
    (sub : M.MemberSubset C B) : Short κ C := by
  obtain ⟨f,fn,inc⟩ := short
  obtain ⟨g,gr,cut⟩ := ZF.exists_restriction Z (pairs Z) f C
  have gf : M.IsSetFunctionFromTo (pairs Z) g C κ := by
    have get x (xc : M.mem x C) : ∃ i, M.mem i κ ∧ Rd_entry_d x i g := by
      obtain ⟨i,ik,xi⟩ := fn.2.1 x (sub x xc)
      exact ⟨i,ik,(cut x i).mpr ⟨xc,xi⟩⟩
    refine ⟨⟨gr,fun x i j xi xj => (fn0_function_l (ZF.modelsKP Z) fn).1.2 x i j
      ((cut x i).mp xi).2 ((cut x j).mp xj).2⟩,fun x => ?_,get⟩
    exact ⟨fun xc => (get x xc).imp fun _ h => h.2,fun ⟨i,xi⟩ => ((cut x i).mp xi).1⟩
  exact ⟨g,fn0_of_function_l (ZF.modelsKP Z) gf,fun x y i j xy xi yj =>
    inc x y i j xy ((cut x i).mp xi).2 ((cut y j).mp yj).2⟩

set_predicate Tail_d / tail_m (κ B C) in M :=
  ⟪∀ x, x ∈ C ↔ x ∈ B ∧ κ ∈ x⟫

theoremₛ tail_acc (bo : M.IsOrdinal b) (tail : Tail_d κ B C)
    (acc : Acc C b a) : M.mem κ a ∧ Acc B b a := by
  obtain ⟨ab,⟨v,va⟩,ub⟩ := acc
  obtain ⟨x,xa,xc,_⟩ := ub v va
  exact ⟨(bo.mem ab).transitive x xa κ ((tail x).mp xc).2,ab,⟨v,va⟩,
    fun y ya => (ub y ya).imp fun z h => ⟨h.1,((tail z).mp h.2.1).1,h.2.2⟩⟩

theoremₛ tail_club (Z : M.Models ZF) (bo : M.IsOrdinal b) (kb : M.mem κ b)
    (cl : ClubIn B b) (tail : Tail_d κ B C) : ClubIn C b := by
  refine ⟨fun x xc => cl.1 x ((tail x).mp xc).1,?_,?_⟩
  · intro x xb
    obtain ⟨t,tb,xt,kt⟩ : ∃ t, M.mem t b ∧ (x = t ∨ M.mem x t) ∧ (κ = t ∨ M.mem κ t) := by
      rcases bo.compare_eq_l Z.1 xb kb with e|l|l
      · exact ⟨κ,kb,Or.inl e,Or.inl rfl⟩
      · exact ⟨κ,kb,Or.inr l,Or.inl rfl⟩
      · exact ⟨x,xb,Or.inl rfl,Or.inr l⟩
    obtain ⟨y,yb,hy,ty⟩ := cl.2.1 t tb
    have lt {v} (h : v = t ∨ M.mem v t) : M.mem v y :=
      h.elim (fun e => e.symm ▸ ty) ((bo.mem yb).transitive t ty v)
    exact ⟨y,yb,(tail y).mpr ⟨hy,lt kt⟩,lt xt⟩
  · intro a ab ne ub
    obtain ⟨ka,_,_,cf⟩ := tail_acc bo tail (show Acc C b a from ⟨ab,ne,ub⟩)
    exact (tail a).mpr ⟨cl.2.2 a ab ne cf,ka⟩

theoremₛ tail_cut (top : Tail_d κ B C) (bottom : Tail_d κ A D)
    (cut : Trace B a A) : Trace C a D := by
  intro x
  rw [bottom x,top x,cut x]
  exact ⟨fun ⟨⟨u,v⟩,w⟩ => ⟨⟨u,w⟩,v⟩,fun ⟨⟨u,w⟩,v⟩ => ⟨⟨u,v⟩,w⟩⟩

set_predicate Trim_d / trim_m (ω κ G b C) in M :=
  ⟪(∃ B, rd_entry0_sat_l(b,B,G) ∧ Tail_d(κ,B,C)) ∨
    ((¬ ∃ B, rd_entry0_sat_l(b,B,G)) ∧ club_sat(C,b) ∧ short_sat(ω,C))⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Preliminary_d / preliminary_m (ω κ θ G) in M using I :=
  ⟪∀ b ∈ θ, Formula.satisfies_isLimitOrdinal_iff(b) → κ ∈ b →
    ((¬ ∃ B, rd_entry0_sat_l(b,B,G)) → Formula.satisfies_isCofinality_iff(ω,b)) ∧
    ∀ B, rd_entry0_sat_l(b,B,G) →
      club_sat(B,b) ∧ (∃ τ ∈ b, short_sat(τ,B)) ∧
      ∀ a, acc_sat(B,b,a) → κ ∈ a →
        (∃ A, rd_entry0_sat_l(a,A,G)) ∧ ∀ A, rd_entry0_sat_l(a,A,G) → trace_sat(B,a,A)⟫

theoremₛ trim_exists (Z : M.Models ZF) (hw : M.IsOmega ω)
    (p : Preliminary_d (pairs Z) ω κ θ G)
    (bt : M.mem b θ) (bl : M.IsLimitOrdinal b) (kb : M.mem κ b) :
    ∃ C, Trim_d ω κ G b C := by
  classical
  by_cases has : ∃ B, Rd_entry_d b B G
  · obtain ⟨B,bb⟩ := has
    obtainₛ C, tail := ⟪x ∈ B | κ ∈ x⟫
    exact ⟨C,Or.inl ⟨B,bb,tail⟩⟩
  obtain ⟨A,co,count⟩ := (ZF.cf_omega_countable_l (pairs Z) Z hw).mp
    ((p b bt bl kb).1 has)
  obtain ⟨C,_,cl,sh,_⟩ := ladder Z hw co count
  exact ⟨C,Or.inr ⟨has,cl,sh⟩⟩

theoremₛ trim_row (Z : M.Models ZF) (hw : M.IsOmega ω) (wk : M.MemberSubset ω κ)
    (p : Preliminary_d (pairs Z) ω κ θ G)
    (bt : M.mem b θ) (bl : M.IsLimitOrdinal b) (kb : M.mem κ b)
    (bc : Trim_d ω κ G b C) :
    ClubIn C b ∧ (∃ τ, M.mem τ b ∧ Short τ C) ∧
      ∀ a, Acc C b a → M.mem κ a ∧ ∀ D, Trim_d ω κ G a D → Trace C a D := by
  rcases bc with ⟨B,bb,tail⟩|⟨_,cl,sh⟩
  · obtain ⟨cl,⟨τ,tb,sh⟩,coh⟩ := (p b bt bl kb).2 B bb
    refine ⟨tail_club Z bl.1 kb cl tail,
      ⟨τ,tb,short_subset Z sh fun x xc => ((tail x).mp xc).1⟩,?_⟩
    intro a acc
    obtain ⟨ka,accB⟩ := tail_acc bl.1 tail acc
    obtain ⟨existsA,cut⟩ := coh a accB ka
    refine ⟨ka,?_⟩
    rintro D (⟨A,aa,td⟩|⟨no,_⟩)
    · exact tail_cut tail td (cut A aa)
    · exact (no existsA).elim
  · have no := discrete Z hw bl.1 cl.1 cl.2.1 sh
    obtain ⟨f,ff,inc⟩ := sh
    exact ⟨cl,⟨κ,kb,f,ff.mono_target_l wk,inc⟩,fun a ha => (no a ha).elim⟩

end InfinitaryCombinatorics.Jensen.Square
