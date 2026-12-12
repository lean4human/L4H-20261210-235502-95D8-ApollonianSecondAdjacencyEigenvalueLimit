-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.Combinatorics.Apollonian.SecondEigenvalueLimit

open D5.S3.Combinatorics.Apollonian.InnerFaceStages

namespace ApollonianProof

private def faceEquiv : (n : ℕ) → ApollonianFace n ≃ Face n
  | 0 => Equiv.refl _
  | n + 1 => Equiv.prodCongr (faceEquiv n) (Equiv.refl _)

private def vertexEquiv : (n : ℕ) → ApollonianVertex n ≃ Vertex n
  | 0 => Equiv.refl _
  | n + 1 => Equiv.sumCongr (vertexEquiv n) (faceEquiv n)

private theorem corner_corresponds (n : ℕ) :
    ∀ (f : ApollonianFace n) (i : Fin 3),
      vertexEquiv n (apollonianCorner n f i) = corner n (faceEquiv n f) i := by
  induction n with
  | zero =>
    intro f i
    rfl
  | succ n ih =>
    rintro ⟨f, omitted⟩ i
    change vertexEquiv (n + 1)
        (if i = omitted then Sum.inr f else Sum.inl (apollonianCorner n f i)) =
      (if i = omitted then Sum.inr (faceEquiv n f)
        else Sum.inl (corner n (faceEquiv n f) i))
    by_cases same : i = omitted
    · simp only [if_pos same] <;> rfl
    · simp only [if_neg same]
      exact congrArg (fun x : Vertex n => (Sum.inl x : Vertex (n + 1))) (ih f i)

private theorem incident_corresponds (n : ℕ) (f : ApollonianFace n)
    (v : ApollonianVertex n) :
    ApollonianIncident n f v ↔ Incident n (faceEquiv n f) (vertexEquiv n v) := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, (corner_corresponds n f i).symm.trans (congrArg (vertexEquiv n) hi)⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, (vertexEquiv n).injective ((corner_corresponds n f i).trans hi)⟩

private theorem adjacent_corresponds (n : ℕ) :
    ∀ u v : ApollonianVertex n,
      apollonianAdjacent n u v ↔ adjacent n (vertexEquiv n u) (vertexEquiv n v) := by
  induction n with
  | zero =>
    intro u v
    rfl
  | succ n ih =>
    intro u v
    cases u with
    | inl u =>
      cases v with
      | inl v => exact ih u v
      | inr f => exact incident_corresponds n f u
    | inr f =>
      cases v with
      | inl v => exact incident_corresponds n f v
      | inr g => rfl

/-- The vertex bijection transports the ordinary adjacency matrix at each stage. -/
private theorem adjacency_reindex (n : ℕ) :
    Matrix.reindex (vertexEquiv n) (vertexEquiv n) ((apollonianGraph n).adjMatrix ℝ) =
      adjacency n := by
  ext i j
  have h := adjacent_corresponds n ((vertexEquiv n).symm i) ((vertexEquiv n).symm j)
  simp only [Equiv.apply_symm_apply] at h
  change (if apollonianAdjacent n ((vertexEquiv n).symm i) ((vertexEquiv n).symm j)
      then (1 : ℝ) else 0) = (if adjacent n i j then 1 else 0)
  by_cases hij : adjacent n i j
  · rw [if_pos (h.mpr hij), if_pos hij]
  · rw [if_neg (fun hTarget => hij (h.mp hTarget)), if_neg hij]

private def targetIndex (n : ℕ) : Fin (Fintype.card (ApollonianVertex n)) :=
  ⟨1, by
    rw [Fintype.card_congr (vertexEquiv n)]
    exact (secondIndex n).isLt⟩

/-- Reindexing preserves the ordered spectrum with multiplicities. -/
private theorem secondEigenvalue_eq (n : ℕ) :
    secondEigenvalue n =
      ((apollonianGraph n).isHermitian_adjMatrix ℝ).eigenvalues₀ (targetIndex n) := by
  have hTarget := (apollonianGraph n).isHermitian_adjMatrix ℝ
  have hUpstream : (adjacency n).IsHermitian := (graph n).isHermitian_adjMatrix ℝ
  have hCharpoly : (adjacency n).charpoly = ((apollonianGraph n).adjMatrix ℝ).charpoly := by
    rw [← adjacency_reindex n]
    exact Matrix.charpoly_reindex (vertexEquiv n) ((apollonianGraph n).adjMatrix ℝ)
  have hSorted := hUpstream.sort_roots_charpoly_eq_eigenvalues₀
  rw [hCharpoly, hTarget.sort_roots_charpoly_eq_eigenvalues₀] at hSorted
  have hAtOne := congrArg (fun l : List ℝ => l[1]?) hSorted
  have hTargetBound : 1 < Fintype.card (ApollonianVertex n) := (targetIndex n).isLt
  have hUpstreamBound : 1 < Fintype.card (Vertex n) := (secondIndex n).isLt
  simp only [List.getElem?_ofFn, dif_pos hTargetBound, dif_pos hUpstreamBound] at hAtOne
  exact Option.some.inj hAtOne.symm

end ApollonianProof

theorem wishpool_solution : wishpool_target_prop := by
  change Filter.Tendsto
    (fun n : ℕ =>
      ((apollonianGraph n).isHermitian_adjMatrix ℝ).eigenvalues₀
        (ApollonianProof.targetIndex n) / (2 : ℝ) ^ ((n : ℝ) / 2))
    Filter.atTop (nhds (Real.sqrt 2))
  have hLimit := D5.S3.Combinatorics.Apollonian.SecondEigenvalueLimit.result
  unfold limitClaim at hLimit
  refine Filter.Tendsto.congr ?_ hLimit
  intro n
  exact congrArg (fun x : ℝ => x / (2 : ℝ) ^ ((n : ℝ) / 2))
    (ApollonianProof.secondEigenvalue_eq n)
