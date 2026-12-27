import Formalizations.CHBracket.FanLevels

/-!
# Arbitrarily wide simultaneous levels, by internal finite induction
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

variable {κ X Y A B R C Q : S.Domain}
open InfinitaryCombinatorics.CountableSupport.BinaryTree
namespace Fan
variable {w U T L E F G D H K I₀ p q r s t u v x y z n m l k i j a b : S.Domain}
local_alias "perf" => Perfect_d pairs w B T p

variable (I : kpair_convention_l.Interpretation S) in
set_predicate Tall_d / tall_m (w p n D) in S using I :=
  ⟪∃ m ∈ w, n ⊆ m ∧ Full_d(p,n,m,D)⟫

include Z

theoremₛ full_next (hw : S.IsOmega w) (h : perf) (hm : S.mem m w)
    (nm : S.MemberSubset n m) (r : Full_d pairs p n m i) (ij : S.SuccessorOf j i) :
    Tall_d pairs w p n j := by
  obtain ⟨E,e,b⟩ := r
  obtain ⟨l,hl,g⟩ := raise_height Z hw h hm
  obtain ⟨F,f⟩ := layer Z p l
  have nl := Miller.go nm (((hw.isOrdinal kp).mem hl).transitive.memberSubset g.1)
  refine ⟨l,hl,nl,F,f,fun s d a H u k => ?_⟩
  obtain ⟨x,m,v,o⟩ := upward Z hw h d a hl nl
  obtain ⟨D,t⟩ := ZF.erase_set_l zf x H
  have bound := ZF.delete_bound_l pairs zf ij k ((u _).mpr ⟨(f _).mpr ⟨m,v⟩,o⟩) t
  obtainₛ Q, q := ⟪z ∈ E | s ⊆ z⟫
  apply b s d a Q q
  refine le_comp zf (size_mono Z hw h (n := _)
    (fun _ y => (e _).mp ((q _).mp y).1)
    (fun _ y => ((f _).mp ((u _).mp ((t _).mp y).1).1).1) ?_) bound
  intro z y
  obtain ⟨w',sz⟩ := (q z).mp y
  obtain ⟨hz,lz⟩ := (e z).mp w'
  obtain ⟨r,v',hr,hv,lr,lv,zr,zv,ne⟩ := sons Z hw h hl (g.2 z hz lz)
  by_cases eq : r = x
  · exact ⟨v',(t _).mpr ⟨(u _).mpr ⟨(f _).mpr ⟨hv,lv⟩,Miller.go sz zv⟩,
      fun w => ne (eq.trans w.symm)⟩,zv⟩
  exact ⟨r,(t _).mpr ⟨(u _).mpr ⟨(f _).mpr ⟨hr,lr⟩,Miller.go sz zr⟩,eq⟩,zr⟩

theoremₛ tall_nat (hw : S.IsOmega w) (h : perf) (hn : S.mem n w) :
    ∀ i, S.mem i w → Tall_d pairs w p n i := by
  apply hw.induction (Tall_d pairs w p n)
  · obtainₛ D, e := ⟪i ∈ w | tall_sat_l(w,p,n,i)⟫ using pairs
    exact ⟨D,e⟩
  · intro o empty
    obtain ⟨E,e⟩ := layer Z p n
    refine ⟨n,hn,fun _ l => l,E,e,fun s a b H u k => ?_⟩
    obtain ⟨_,t⟩ := k
    obtain ⟨x,i,_⟩ := t.1.2.2 _ ((u s).mpr ⟨(e _).mpr ⟨a,b⟩,fun _ v => v⟩)
    exact empty x i
  rintro i _ ⟨_,m,k,f⟩ j l
  exact full_next Z hw h m k f l

theoremₛ wide (hw : S.IsOmega w) (h : perf) (hn : S.mem n w)
    (small : Finite_d pairs w D) : Tall_d pairs w p n D := by
  obtain ⟨i,a,b⟩ := small
  obtain ⟨m,t,c,d⟩ := tall_nat Z hw h hn _ a
  exact ⟨m,t,c,full_mono Z hw h t (fun _ l => l) b d⟩

end Fan
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
