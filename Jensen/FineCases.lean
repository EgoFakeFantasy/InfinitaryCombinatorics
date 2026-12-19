import FineCofinal

/-! # The two countable-cofinality exceptions

At a minimal nonempty location there is no last instruction. A final
instruction could be removed by adding its finite output to the
parameters. Thus a countable hull with full reach supplies a cofinal
sequence of proper cuts, and hence a countable cofinal subset of β. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U V B D W R s t r v X Y T j m n p q a b x y z w i k e f β d c u l α A C : M.Domain}

variable {Z : M.Models ZF}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Prior_d / prior_m (ω U B W s β) in M using I :=
  ⟪∀ t, Earlier_d(W,s,t) → ∀ q, Finite_d(ω,q) → Incl_d(q,U) → Abundant_d(B,t,β,q)⟫

theoremₛ Critical.no_last (H : Critical Z ω U B W s β p b)
    (prev : Prior_d (pairs Z) ω U B W s β) (es : M.mem e s) :
    ∃ f, M.mem f s ∧ Rd_entry_d e f W := by
  apply Classical.byContradiction
  intro n
  obtain ⟨r,g⟩ := pred_ex Z W s e
  obtain ⟨m,l,k,_,lu,_,fl⟩ := H.top e es
  obtainₛ q, add := ⟪p ∪ l⟫
  have fq := ZF.finite_union_l (pairs Z) Z H.hw H.fp fl add
  have qu : M.MemberSubset q U := fun x xq => ((add x).mp xq).elim (H.pu x) (lu x)
  obtain ⟨i,ib,bi,Y,c,sub⟩ := prev r (g.earlier H.ord es) q fq qu b H.th.1.1
  have py : M.MemberSubset p Y := fun x xp => c.2.1 x ((add x).mpr (Or.inl xp))
  refine H.th.1.2 i ib bi ⟨Y,⟨c.1,py,py,c.2.2.2.1,?_⟩,sub⟩
  intro f fs a d h ay
  rcases H.ord.cmp fs es with eq|fe|ef
  · subst f
    obtain ⟨rfl,rfl⟩ := rule_unique k h
    exact fun x xl => c.2.1 x ((add x).mpr (Or.inr xl))
  · exact c.2.2.2.2 f ((g f).mpr ⟨fs,fe⟩) a d h ay
  · exact (n ⟨f,fs,ef⟩).elim

theoremₛ Critical.small_reach (H : Critical Z ω U B W s β p b) (zfc : M.Models ZFC)
    (ne : ∃ e, M.mem e s) (prev : Prior_d (pairs Z) ω U B W s β)
    (top : Sparse_d (pairs Z) ω s) (small : M.CardinalLessOrEqual (pairs Z) X ω)
    (reach : Reach_d W s X s) : M.IsCofinality (pairs Z) ω β := by
  let I := pairs Z
  obtainₛ A, read := ⟪e ∈ s | On_d(e,X)⟫
  have cnt := top.active zfc H.hw H.top small read
  have sub : M.MemberSubset A s := fun e ea => ((read e).mp ea).1
  have cof e (es : M.mem e s) : ∃ f, M.mem f A ∧ Rd_entry_d e f W := by
    obtain ⟨g,gs,eg⟩ := H.no_last prev es
    obtain ⟨_,f,fs,onf,gf⟩ := (reach g).mp gs
    exact ⟨f,(read f).mpr ⟨fs,onf⟩,gf.elim (fun eq => eq ▸ eg) (H.ord.trans es gs fs eg)⟩
  obtain ⟨e,es⟩ := ne
  have unb := H.cofinal_trace sub ((cof e es).imp fun _ h => h.1) cof
  obtainₛ F, fn, edge := ⟪f ∈ A ↦ x ∈ β | AtCut_d(B,W,s,β,p,b,f,x)⟫ using I
  case total => exact fun f fa => H.atCut (sub _ fa)
  case unique => exact fun _ _ _ _ h g => AtCut_d.unique Z H.bl.1 h g
  case bound =>
    intro f x _ h
    obtain ⟨_,_,g⟩ := h
    exact g.1
  obtainₛ D, ran := ⟪ranₛ(F)⟫ using I
  have db : M.MemberSubset D β := by
    intro x xd
    obtain ⟨_,h⟩ := (ran _).mp xd
    exact fn.output_mem_of_pairMember h
  refine (ZF.cf_omega_countable_l I Z H.hw).mpr
    ⟨D,⟨H.bl,db,fun z => ⟨?_,?_⟩⟩,small_image zfc Z cnt fn ran⟩
  · intro zb
    obtain ⟨f,fa,x,v,zx⟩ := unb z zb
    exact ⟨x,(ran x).mpr ⟨f,(edge f x).mpr ⟨fa,v⟩⟩,zx⟩
  · rintro ⟨x,xd,zx⟩
    exact H.bl.1.transitive x (db x xd) _ zx

theoremₛ Critical.driver_or_omega (H : Critical Z ω U B W s β p b) (zfc : M.Models ZFC)
    (ne : ∃ e, M.mem e s) (prev : Prior_d (pairs Z) ω U B W s β)
    (base : Sparse_d (pairs Z) ω B) (top : Sparse_d (pairs Z) ω s)
    (gen : Hull_d U B s β p p U) :
    (∃ q a, Driver Z ω U B W s β p q b a) ∨ M.IsCofinality (pairs Z) ω β := by
  classical
  by_cases ex : ∃ i, M.mem i β ∧ Rise_d U B W s p p i s
  · obtain ⟨i,ib,w⟩ := ex
    obtain ⟨a,q,g⟩ := H.guide ib w
    by_cases nn : ∃ x, M.mem x a
    · exact Or.inl ⟨q,a,g.approach H nn,g,gen⟩
    obtain ⟨X,k,r⟩ := g.2.2.1.2.2.2
    have cnt := H.toBasis.countable_hull zfc base top k (fun x hx => nn ⟨x,hx⟩)
      H.fp g.2.2.1.1
    exact Or.inr (H.small_reach zfc ne prev top cnt r)
  exact Or.inr (H.bounded zfc fun i ib k => ex ⟨i,ib,k⟩)

end InfinitaryCombinatorics.Jensen.Fine
