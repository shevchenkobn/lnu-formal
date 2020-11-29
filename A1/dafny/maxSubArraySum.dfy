/**
 * Provided functions were missing preconditions, so they were added.
 * int datatype was replaced with nat for indices.
 * Some invariants were added to while loops too.
 * Also, some minor formatting changes were done.
 *
 * At the bottom of the file there are some functions, added for convenience of testing and verification.
 */

method Main() {
  // var arr := toArray([-3,6,-1,9,-8,10,3,-5,1]);
  var arr := toArray([-101,-101,-101]); // this array leads to maxSubArraySum == -100 due to implementation limitation.
  var subarraySum := maxSubArraySum(arr, 0, arr.Length - 1);
  print "maxSubArraySum: ", subarraySum;
}

// A utility funtion to find maximum of two integers 
method max(x:int, y:int) returns (i:int)
  ensures i == (if x < y then y else x)
{
  if(x>y){return x;} else {return y;} 
}
    
// A utility funtion to find maximum of three integers 
method max3(a:int, b:int, c:int) returns (i:int)
  ensures i == (if a < b then (if b < c then c else b) else (if a < c then c else a))
{
  var q:=max(a,b);
  var s:= max(q, c);
  return s;
}

/**
 * Dafny doesn't accept the commented postcondition as a proof of the function.
 */
// Find the maximum possible sum in arr[] auch that arr[m] is part of it 
method maxCrossingSum(arr:array<int>, l:nat, m:nat, h:nat) returns (z:int)
  requires l <= m <= h <= arr.Length - 1
  // ensures forall i, j :: l <= i <= m <= j <= h ==> z == -100 || z >= SumArr(arr, i, j)// || SumArr(arr, i, j) <= -100
{ 
  // Include elements on left of mid. 
  var sum := 0; 
  var left_sum := -100; 
  var i := m;
  while (i >= l)
    decreases i - l
    invariant left_sum == -100 || left_sum >= sum
  { 
    sum := sum + arr[i]; 
    if (sum > left_sum){left_sum := sum;} 
    i:=i-1;
  } 

  // Include elements on right of mid 
  sum := 0; 
  var right_sum := -100; 
  i := m+1;
  while(i<=h)
    decreases h - i
    invariant right_sum == -100 || right_sum >= sum
  { 
    sum := sum + arr[i]; 
    if (sum > right_sum){right_sum := sum; } 

    i:=i+1;
  } 

  // Return sum of elements on left and right of mid 
  // returning only left_sum + right_sum will fail for [-2, 1] 
  var ret:= max3(left_sum + right_sum, left_sum, right_sum);
  // z := ret;
  return ret;
}

/**
 * Dafny doesn't accept the commented postcondition as a proof of the function.
 */
// Returns sum of maxium sum subarray in aa[l..h] 
method maxSubArraySum(arr:array<int>, l:nat , h:nat) returns (z:int)
  requires l <= h <= arr.Length - 1
  decreases h - (l + h) / 2, (l + h) / 2 - l
  // ensures forall i, j :: l <= i <= j <= h ==> z == -100 || z >= SumArr(arr, i, j)// || SumArr(arr, i, j) <= -100
{ 
  // Base Case: Only one element 
  if (l == h) {
    var ret:= arr[l];
    return ret;
  }

  // Find middle point 
  var m := (l + h)/2;

  /* Return maximum of following three possible cases 
    a) Maximum subarray sum in left half 
    b) Maximum subarray sum in right half 
    c) Maximum subarray sum such that the subarray crosses the midpoint */
  var a:=maxSubArraySum(arr, l, m);
  var b:= maxSubArraySum(arr, m+1, h);
  var c := maxCrossingSum(arr, l, m, h);
  var ret:= max3(a,b,c); 
  return ret;
}

/**
 * This method creates an array with the same content as supplied sequence.
 * It was added to avoid repeating arr[0] := 1; arr[1] := 23; .... every time testing was done.
 */
method toArray(sequence: seq<int>) returns (arr: array<int>)
  ensures |sequence| == arr.Length
  ensures forall i::0 <= i < |sequence| ==> sequence[i] == arr[i]
{
  arr := new int[|sequence|];
  forall i | 0 <= i < |sequence|
  {
    arr[i] := sequence[i];
  }
  return arr;
}

/**
 * A recursive helper function for postcondition of maxSubArraySum() and maxCrossingSum()
 */
function SumArr(arr: array<int>, from: nat, to: nat): int
  requires from < arr.Length
  requires to < arr.Length
  decreases if from > to then from - to else if from < to then to - from else 0
  reads arr
{
  if from > to then
    SumArr(arr, from, to + 1) + arr[to]
  else if from < to then
    SumArr(arr, from + 1, to) + arr[from]
  else
    arr[from]
}
