import CategoryWords

/-! Finite changes of Baire reals, implemented on arbitrary internal words. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace BaireCategory
variable {w θ U Q O I N z d l h g c κ A C L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f e t P W γ δ α : M.Domain}

section
variable (M : Structure.{u})

/-- Write s over the beginning of u, preserving the rest of u. -/
set_predicate Splice_d / splice_m (s u r) in M :=
  ⟪s ⊆ r ∧ (∀ v ∈ r, v ∈ s ∨ v ∈ u) ∧
    ∀ i a, entry_sat_l(i,a,u) → entry_sat_l(i,a,r) ∨ ∃ b, entry_sat_l(i,b,s)⟫

private set_predicate Write_d / write_m (s n u i a) in M :=
  ⟪entry_sat_l(i,a,s) ∨ (¬ i ∈ n ∧ entry_sat_l(i,a,u))⟫
end

private theoremₛ overwrite (fs : M.IsSetFunctionFromTo pairs s n w)
    (fu : M.IsSetFunctionFromTo pairs u m w) (le : M.MemberSubset n m) :
    ∃ r, M.IsSetFunctionFromTo pairs r m w ∧ Splice_d M s u r := by
  let ρ := (((Definable.nilEnv w).push s).push n).push u
  let φ : BinarySchema 3 := {
    code := closedₛ write_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i a : φ.denote ρ i a ↔ Write_d M s n u i a :=
    readₛ write_sat_l M Z.1 ((ρ.push i).push a)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨r,fr,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := m) (Y := w) (by
    intro i hi
    by_cases old : M.mem i n
    · obtain_dep ⟨a,ha,ia⟩ := fs.2.2 i old
      exact ⟨a,ha,(rel i a).mpr (.inl ia)⟩
    obtain_dep ⟨a,ha,ia⟩ := fu.2.2 i hi
    exact ⟨a,ha,(rel i a).mpr (.inr ⟨old,ia⟩)⟩)
  refine ⟨r,fr,graph_le Z fs ?_,?_,?_⟩
  · intro i a ia
    have hi := fs.input_mem_of_pairMember ia
    obtain_dep ⟨b,ib⟩ := (fr.2.1 i).mp (le i hi)
    exact fs.1.2 i b a (((rel i b).mp (law i b ib)).resolve_right fun h => h.1 hi) ia ▸ ib
  · intro v hv
    obtain_dep ⟨i,a,va⟩ := fr.1.1 v hv
    rcases (rel i a).mp (law i a ⟨v,va,hv⟩) with ⟨z,za,zs⟩ | ⟨_,y,ya,yu⟩
    · exact .inl (kpair_unique_l M Z.1 za va ▸ zs)
    exact .inr (kpair_unique_l M Z.1 ya va ▸ yu)
  intro i a ia
  by_cases old : M.mem i n
  · exact .inr ((fs.2.1 i).mp old)
  obtain_dep ⟨b,ib⟩ := (fr.2.1 i).mp (fu.input_mem_of_pairMember ia)
  have iu := ((rel i b).mp (law i b ib)).resolve_left (fun h => old (fs.input_mem_of_pairMember h))
  exact .inl (fu.1.2 i b a iu.2 ia ▸ ib)

theoremₛ splice (hw : M.IsOmega w) (space : Fseq_space_d pairs w w S)
    (hs : M.mem s S) (hu : M.mem u S) : ∃ r, M.mem r S ∧ Splice_d M s u r := by
  obtain_dep ⟨n,hn,fs⟩ := (space s).mp hs
  obtain_dep ⟨m,hm,fu⟩ := (space u).mp hu
  by_cases le : M.MemberSubset n m
  · obtain_dep ⟨r,fr,test⟩ := overwrite Z fs fu le
    exact ⟨r,(space r).mpr ⟨m,hm,fr⟩,test⟩
  have sub : M.MemberSubset m n := by
    have ord := hw.isOrdinal kp
    rcases KP.ordinal_trichotomy_l kp (ord.mem hn) (ord.mem hm) with eq | nm | mn
    · subst m
      exact fun _ h => h
    · exact (le ((ord.mem hm).transitive.memberSubset nm)).elim
    exact (ord.mem hn).transitive.memberSubset mn
  exact ⟨s,hs,fun _ h => h,fun _ h => .inl h,
    fun i _ ia => .inr ((fs.2.1 i).mp (sub i (fu.input_mem_of_pairMember ia)))⟩

/-- Overwrite by s, extend, and restore u. The intervening extension
is included in the union of the initial s and the restored word. -/
theoremₛ restore (ft : M.IsSetFunctionFromTo pairs t n w)
    (write : Splice_d M s u p) (ext : M.MemberSubset p t) (back : Splice_d M u t r) :
    ∀ v, M.mem v t → M.mem v s ∨ M.mem v r := by
  intro v hv
  obtain_dep ⟨i,a,va⟩ := ft.1.1 v hv
  have ia : Entry_d M i a t := ⟨v,va,hv⟩
  rcases back.2.2 i a ia with ⟨z,za,zr⟩ | ⟨b,ib⟩
  · exact .inr (kpair_unique_l M Z.1 za va ▸ zr)
  have vp : M.mem v p := by
    have hit : ∃ x, Entry_d M i x p := by
      rcases write.2.2 i b ib with h | ⟨c,h⟩
      · exact ⟨b,h⟩
      exact ⟨c,entry_le write.1 h⟩
    obtain_dep ⟨x,ix⟩ := hit
    have eq := ft.1.2 i x a (entry_le ext ix) ia
    subst x
    obtain_dep ⟨z,za,zp⟩ := ix
    exact kpair_unique_l M Z.1 za va ▸ zp
  exact (write.2.1 v vp).imp_right (back.1 v)

end BaireCategory

end InfinitaryCombinatorics.CountableSupport
