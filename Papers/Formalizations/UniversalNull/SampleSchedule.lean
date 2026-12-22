import Formalizations.UniversalNull.SampleRates

/-! Choose lower bounds before mixing. An entry of the schedule is
a relation on events and denominators, witnessed by one panel and
one trial filter for that entire level. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
variable {A B R S D V z b F G T x y a d t : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Birth
variable {w U W X Y I J L H K Q P E C i j k l n f g h u v m p q r s : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

open CantorMass
local_alias "prod" => M.IsCartesianProduct pairs
variable {N O M' N' Q' J' I' U' V' L' F' G' E' B' D' : M.Domain}

section
variable (K₀ : kpair_convention_l.Interpretation M)
set_predicate Feasible_d / feasible_m (w A R z D) in M using K₀ :=
  ⟪∃ J I L F, trials_sat_l(w,J,I,L) ∧ rates_sat_l(A,R,z,J,L,F,D)⟫

set_predicate Schedule_d / schedule_m (w A R z B) in M using K₀ :=
  ⟪(∀ i ∈ w, ∃ D, entry_sat_l(i,D,B) ∧ Feasible_d(w,A,R,z,D) ∧
      ∀ E, entry_sat_l(i,E,B) → Formula.satisfies_extensionalEq_iff_eq(D,E)) ∧
    ∀ x ∈ A, ¬ Formula.satisfies_extensionalEq_iff_eq(x,z) →
      ∃ i ∈ w, ∃ D, entry_sat_l(i,D,B) ∧ ∃ n ∈ w, entry_sat_l(x,n,D)⟫

set_predicate CoversClass_d / coversClass_m (w A R z C i D) in M using K₀ :=
  ⟪Feasible_d(w,A,R,z,D) ∧ ∀ x ∈ A, entry_sat_l(i,x,C) → ∃ n ∈ w, entry_sat_l(x,n,D)⟫
set_predicate ScheduledPanel_d / scheduledPanel_m (A R z J L B i F) in M using K₀ :=
  ⟪∃ D, entry_sat_l(i,D,B) ∧ rates_sat_l(A,R,z,J,L,F,D)⟫
end

theoremₛ schedule (levels : ∀ i, M.mem i w → ∃ J I L F, Trials_d pairs w J I L ∧
      Panel_d pairs A R z J F ∧ ∀ x, M.mem x A → ent i x C →
        ∃ n, M.mem n w ∧ Frequent_d pairs L F n x)
    (cover : ∀ x, M.mem x A → x ≠ z → ∃ i, M.mem i w ∧ ent i x C) :
    ∃ B, Schedule_d pairs w A R z B := by
  obtainₛ X,ax := ⟪A × w⟫ using pairs
  obtainₛ Q,pow := ⟪𝒫(X)⟫
  let ρ := (((((Definable.nilEnv w).push w).push A).push R).push z).push C
  let φ : BinarySchema 5 := {
    code := closedₛ coversClass_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read i D : φ.denote ρ i D ↔ CoversClass_d pairs w A R z C i D :=
    readₛ coversClass_sat_l pairs Z.1 ((ρ.push i).push D) (.bound 6) (.bound 5) (.bound 4)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨B,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := Q) (by
    intro i hi
    obtain_dep ⟨J,I,L,F,tr,panel,freq⟩ := levels i hi
    obtainₛ U,un := ⟪A ∪ w⟫
    obtainₛ D,rel,graph := ⟪x,n ∈ U | x ∈ A ∧ n ∈ w ∧ frequent_sat_l(L,F,n,x)⟫ using pairs
    refine ⟨D,(pow D).mpr ?_,(read i D).mpr ⟨⟨J,I,L,F,tr,panel,?_⟩,?_⟩⟩
    · intro t ht
      obtain_dep ⟨x,n,key⟩ := rel.1 t ht
      obtain ⟨_,_,hx,hn,_⟩ := (graph x n).mp ⟨t,key,ht⟩
      exact (ax t).mpr ⟨x,hx,n,hn,key⟩
    · exact fun x n xn => ((graph x n).mp xn).2.2.2.2
    intro x hx ix
    obtain_dep ⟨n,hn,fr⟩ := freq x hx ix
    exact ⟨n,hn,(graph x n).mpr ⟨(un x).mpr (.inl hx),(un n).mpr (.inr hn),hx,hn,fr⟩⟩)
  refine ⟨B,?_,?_⟩
  · intro i hi
    obtain_dep ⟨D,_,id'⟩ := fn.2.2 i hi
    exact ⟨D,id',((read i D).mp (law i D id')).1,fun E => fn.1.2 i D E id'⟩
  intro x hx ne
  obtain_dep ⟨i,hi,ix⟩ := cover x hx ne
  obtain_dep ⟨D,_,id'⟩ := fn.2.2 i hi
  exact ⟨i,hi,D,id',((read i D).mp (law i D id')).2 x hx ix⟩

theoremₛ sync_rates (hw : M.IsOmega w) (sch : Schedule_d pairs w A R z B)
    (fin : Finite_d pairs w K) (sub : M.MemberSubset K w) :
    ∃ J I L g, Trials_d pairs w J I L ∧ ∀ i, M.mem i K → ∃ F, ent i F g ∧
      (∀ G, ent i G g → F = G) ∧ Panel_d pairs A R z J F ∧
      ∀ D, ent i D B → ∀ x n, ent x n D → Frequent_d pairs L F n x := by
  have levels i (hi : M.mem i w) : ∃ J I L, Trials_d pairs w J I L ∧
      ∀ D, ent i D B → ∃ F, Rates_d pairs A R z J L F D := by
    obtain_dep ⟨D,_,⟨J,I,L,F,tr,rates⟩,uniq⟩ := sch.1 i hi
    exact ⟨J,I,L,tr,fun E ie => ⟨F,(uniq E ie) ▸ rates⟩⟩
  obtain_dep ⟨J,I,L,tr,all⟩ := common_rates Z hw fin levels sub
  obtainₛ Q,pow := ⟪𝒫(A)⟫
  obtainₛ P,space := ⟪J ⟶ Q⟫ using pairs
  let ρ := ((((((Definable.nilEnv w).push A).push R).push z).push J).push L).push B
  let φ : BinarySchema 6 := {
    code := closedₛ scheduledPanel_m (.bound 7) (.bound 6) (.bound 5) (.bound 4)
      (.bound 3) (.bound 2) (.bound 1) .newest }
  have read i F : φ.denote ρ i F ↔ ScheduledPanel_d pairs A R z J L B i F :=
    readₛ scheduledPanel_sat_l pairs Z.1 ((ρ.push i).push F) (.bound 7) (.bound 6) (.bound 5)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨g,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := K) (Y := P) (by
    intro i hi
    obtain_dep ⟨D,id',_⟩ := sch.1 i (sub i hi)
    obtain_dep ⟨F,panel,freq⟩ := all i hi D id'
    obtain_dep ⟨U,pw,ff,states⟩ := panel
    have eq := Z.1.eq_of_same_members U Q fun x => (pw x).trans (pow x).symm
    exact ⟨F,(space F).mpr (eq ▸ ff),(read i F).mpr ⟨D,id',⟨U,pw,ff,states⟩,freq⟩⟩)
  refine ⟨J,I,L,g,tr,?_⟩
  intro i hi
  obtain_dep ⟨F,_,if'⟩ := fn.2.2 i hi
  obtain_dep ⟨D,id',panel,freq⟩ := (read i F).mp (law i F if')
  obtain_dep ⟨U,_,_,unique⟩ := sch.1 i (sub i hi)
  exact ⟨F,if',fun G => fn.1.2 i F G if',panel,
    fun E ie => ((unique D id').symm.trans (unique E ie)) ▸ freq⟩


end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
